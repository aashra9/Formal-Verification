module toggle_pair (
    input  logic clk,
    input  logic rst_n,
    input  logic en,
    output logic a,
    output logic b
);
    // Reachable states are only (0,0) and (1,1): a and b always agree.
    always_ff @(posedge clk) begin
        if (!rst_n) begin
            a <= 1'b0;
            b <= 1'b0;
        end else if (en) begin
            a <= ~a;
            b <= ~b;
        end
    end
endmodule
