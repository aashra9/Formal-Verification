// Proof configuration: a 2-entry FIFO. The RTL is parameterized; deeper
// configurations are dramatically harder for the SMT solver, so the formal
// harness proves the 2-entry instance and the RTL default (DEPTH=4) is for
// integration/synthesis use. See code/05_ready_valid_fifo/README.md.
module ready_valid_fifo_props #(
    parameter int unsigned WIDTH = 8,
    parameter int unsigned DEPTH = 2
) (
    input logic clk
);
    logic rst_n;
    logic             in_valid;
    logic             in_ready;
    logic [WIDTH-1:0] in_data;
    logic             out_valid;
    logic             out_ready;
    logic [WIDTH-1:0] out_data;
    logic past_valid;

    initial past_valid = 1'b0;
    always @(posedge clk) past_valid <= 1'b1;

    // Assume one reset cycle at trace start, then released.
    always @(posedge clk) begin
        if (!past_valid) assume (!rst_n);
        else assume (rst_n);
    end

    ready_valid_fifo #(.WIDTH(WIDTH), .DEPTH(DEPTH)) dut (
        .clk(clk), .rst_n(rst_n),
        .in_valid(in_valid), .in_ready(in_ready), .in_data(in_data),
        .out_valid(out_valid), .out_ready(out_ready), .out_data(out_data)
    );

    logic do_push;
    logic do_pop;
    assign do_push = in_valid && in_ready;
    assign do_pop  = out_valid && out_ready;

    // Environment contract: hold valid/data while stalled.
    always @(posedge clk) begin
        if (past_valid && $past(rst_n) && $past(in_valid && !in_ready)) begin
            assume (in_valid);
            assume ($stable(in_data));
        end
    end

    // ------------------------------------------------------------------
    // Reference model: a DEPTH-entry shift queue. Slots are separate
    // registers indexed only by constants (solver-friendly), and the
    // head is always slot 0.
    // ------------------------------------------------------------------
    logic [WIDTH-1:0] rq [0:DEPTH-1];
    logic [$clog2(DEPTH+1)-1:0] rcount;

    genvar i;
    generate
        for (i = 0; i < DEPTH; i++) begin : g_slots
            always @(posedge clk) begin
                if (!rst_n) begin
                    rq[i] <= '0;
                end else begin
                    if (do_pop && i < DEPTH-1) rq[i] <= rq[i+1];
                    // Tail index after this cycle's operations: rcount + push - pop.
                    if (do_push && ((do_pop && rcount == i+1) || (!do_pop && rcount == i)))
                        rq[i] <= in_data;
                end
            end
        end
    endgenerate

    always @(posedge clk) begin
        if (!rst_n) rcount <= '0;
        else unique case ({do_push, do_pop})
            2'b10: rcount <= rcount + 1'b1;
            2'b01: rcount <= rcount - 1'b1;
            default: rcount <= rcount;
        endcase
    end

    always @(posedge clk) begin
        if (past_valid && $past(rst_n)) begin
            // End-to-end correspondence with the reference queue.
            a_in_ready_means_space: assert (in_ready == (rcount < DEPTH));
            a_out_valid_means_data: assert (out_valid == (rcount != 0));
            a_no_push_when_full: assert (!(do_push && rcount == DEPTH));
            a_no_pop_when_empty: assert (!(do_pop && rcount == 0));
            if (out_valid) a_data_order: assert (out_data == rq[0]);

            // Covers: witness the corner cases.
            c_fill: cover (rcount == DEPTH);
            c_drain: cover ($past(rcount) == 1 && rcount == 0);
            c_simul: cover (do_push && do_pop && rcount > 0 && rcount < DEPTH);
            c_backpressure: cover (in_valid && !in_ready);
        end
    end
endmodule
