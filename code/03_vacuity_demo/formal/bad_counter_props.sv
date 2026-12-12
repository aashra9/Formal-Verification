module bad_counter_props (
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

    bad_counter dut (.clk(clk), .rst_n(rst_n), .en(en), .count(count));

    // BAD ASSUMPTION (overconstrains environment): never increment.
    always @(posedge clk) begin
        if (rst_n) assume (!en);
    end

    always @(posedge clk) begin
        if (past_valid && $past(rst_n)) begin
            a_not_7_vacuous: assert (count != 3'd7);
            c_reaches_6: cover (count == 3'd6);
        end
    end
endmodule
