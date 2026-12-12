`ifndef DUT
`define DUT counter_buggy
`endif

module counter_props (
    input logic clk
);
    logic en;
    logic [2:0] count;
    logic rst_n;
    logic past_valid;
    initial past_valid = 1'b0;
    always @(posedge clk) past_valid <= 1'b1;

    // Assume one reset cycle at trace start, then released.
    always @(posedge clk) begin
        if (!past_valid) assume (!rst_n);
        else assume (rst_n);
    end

    `DUT dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count));

    always @(posedge clk) begin
        if (past_valid && $past(rst_n)) begin
            a_bound: assert (count <= 3'd6);
            c_reaches_6: cover (count == 3'd6);
        end
    end
endmodule
