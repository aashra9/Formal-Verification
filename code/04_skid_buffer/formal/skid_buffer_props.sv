module skid_buffer_props #(
    parameter int unsigned WIDTH = 8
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

    skid_buffer #(.WIDTH(WIDTH)) dut (
        .clk(clk), .rst_n(rst_n),
        .in_valid(in_valid), .in_ready(in_ready), .in_data(in_data),
        .out_valid(out_valid), .out_ready(out_ready), .out_data(out_data)
    );

    // Environment contract: hold valid/data while stalled.
    always @(posedge clk) begin
        if (past_valid && $past(rst_n) && $past(in_valid && !in_ready)) begin
            assume (in_valid);
            assume ($stable(in_data));
        end
    end

    // ------------------------------------------------------------------
    // Shadow model: a 2-entry queue (output register + skid register),
    // kept as two scalar slots to stay solver-friendly.
    // ------------------------------------------------------------------
    logic [WIDTH-1:0] q0, q1;
    logic [1:0]       qcount;
    logic             qhead;

    logic push;
    logic pop;
    assign push = in_valid && in_ready;
    assign pop  = out_valid && out_ready;

    logic [WIDTH-1:0] head;
    assign head = qhead ? q1 : q0;

    always @(posedge clk) begin
        if (!rst_n) begin
            qcount <= 2'd0;
            qhead  <= 1'b0;
            q0     <= '0;
            q1     <= '0;
        end else begin
            if (push) begin
                if (qcount == 2'd0) begin
                    if (qhead) q1 <= in_data; else q0 <= in_data;
                end else if (qcount == 2'd1) begin
                    if (qhead) q0 <= in_data; else q1 <= in_data;
                end else if (pop) begin
                    // Full queue with a simultaneous pop: the head slot is
                    // freed, so the pushed item becomes the new tail there.
                    if (qhead) q1 <= in_data; else q0 <= in_data;
                end
            end
            case ({push, pop})
                2'b10: qcount <= qcount + 2'd1;
                2'b01: qcount <= qcount - 2'd1;
                default: qcount <= qcount;
            endcase
            if (pop) qhead <= ~qhead;
        end
    end

    always @(posedge clk) begin
        if (past_valid && $past(rst_n)) begin
            // Combined model invariant: handshake flags and head data agree
            // with the shadow queue. (BMC-checked: model correspondence is
            // not 1-inductive, see the notes on induction strengthening.)
            a_model: assert (
                (in_ready == (qcount < 2'd2 || out_ready)) &&
                (out_valid == (qcount != 2'd0)) &&
                (!out_valid || (out_data == head))
            );

            // Transfer stability while stalled
            if ($past(out_valid && !out_ready))
                a_out_stable_when_stalled: assert (out_valid && $stable(out_data));

            // Covers: witness the interesting scenarios
            c_passthrough: cover (in_valid && in_ready && (!out_valid || out_ready));
            c_stall_then_release: cover ($past(out_valid && !out_ready) && out_ready);
            c_back_to_back: cover ($past(push && pop) && push);
            c_fill: cover (qcount == 2'd2);
        end
    end
endmodule
