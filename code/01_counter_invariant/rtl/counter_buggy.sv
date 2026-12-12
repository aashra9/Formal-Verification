module counter_buggy (
    input  logic       clk,
    input  logic       rst_n,
    input  logic       en,
    output logic [2:0] count
);
    always_ff @(posedge clk) begin
        if (!rst_n)
            count <= 3'd0;
        else if (en) begin
            if (count == 3'd7)
                count <= 3'd0;
            else
                count <= count + 3'd1;
        end
    end
endmodule
