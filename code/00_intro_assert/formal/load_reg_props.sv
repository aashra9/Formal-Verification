module load_reg_props #(
    parameter int unsigned WIDTH = 8
) (
    input logic clk
);
    logic load;
    logic [WIDTH-1:0] in_data;
    logic [WIDTH-1:0] q;
    logic rst_n;
    logic past_valid;
    initial past_valid = 1'b0;
    always @(posedge clk) past_valid <= 1'b1;

    // Assume one reset cycle at trace start, then released.
    always @(posedge clk) begin
        if (!past_valid) assume (!rst_n);
        else assume (rst_n);
    end

    load_reg #(.WIDTH(WIDTH)) dut (
        .clk(clk), .rst_n(rst_n), .load(load), .in_data(in_data), .q(q)
    );

    always @(posedge clk) begin
        if (past_valid && $past(rst_n)) begin
            if ($past(load)) a_load_captures: assert (q == $past(in_data));
            if (!$past(load)) a_hold_when_no_load: assert (q == $past(q));
            c_load: cover (load && !$past(load));
        end
    end
endmodule
