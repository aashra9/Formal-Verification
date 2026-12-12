`ifndef DUT
`define DUT handshake_fsm_buggy
`endif

module handshake_props (
    input logic clk
);
    logic start, req, gnt, busy;
    logic rst_n;
    logic past_valid;
    initial past_valid = 1'b0;
    always @(posedge clk) past_valid <= 1'b1;

    // Assume one reset cycle at trace start, then released.
    always @(posedge clk) begin
        if (!past_valid) assume (!rst_n);
        else assume (rst_n);
    end

    `DUT dut (.clk(clk), .rst_n(rst_n), .start(start), .req(req), .gnt(gnt), .busy(busy));

    always @(posedge clk) begin
        if (past_valid && $past(rst_n)) begin
            a_mutex_req_gnt: assert (!(req && gnt));
            a_busy_def: assert (busy == (req || gnt));
            c_handshake: cover ($past(req) && gnt);
        end
    end
endmodule
