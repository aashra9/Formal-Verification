module bad_counter (
    input  logic       clk,
    input  logic       rst_n,
    input  logic       en,
    output logic [2:0] count
);
    always_ff @(posedge clk) begin
        if (!rst_n)
            count <= 3'd0;
        else if (en)
            count <= count + 3'd1;
    end
endmodule
