module skid_buffer #(
    parameter int unsigned WIDTH = 8
) (
    input  logic             clk,
    input  logic             rst_n,

    input  logic             in_valid,
    output logic             in_ready,
    input  logic [WIDTH-1:0] in_data,

    output logic             out_valid,
    input  logic             out_ready,
    output logic [WIDTH-1:0] out_data
);

    logic             skid_valid;
    logic [WIDTH-1:0] skid_data;

    assign in_ready = !skid_valid;

    always_ff @(posedge clk) begin
        if (!rst_n) begin
            out_valid  <= 1'b0;
            out_data   <= '0;
            skid_valid <= 1'b0;
            skid_data  <= '0;
        end else begin
            // Accept into skid register when output is stalled and input is offered.
            if (in_valid && in_ready && out_valid && !out_ready) begin
                skid_valid <= 1'b1;
                skid_data  <= in_data;
            end

            // Output register can accept a new transfer when empty or being drained.
            if (!out_valid || out_ready) begin
                if (skid_valid) begin
                    out_valid  <= 1'b1;
                    out_data   <= skid_data;
                    skid_valid <= 1'b0;
                end else if (in_valid && in_ready) begin
                    out_valid <= 1'b1;
                    out_data  <= in_data;
                end else begin
                    out_valid <= 1'b0;
                end
            end
        end
    end

endmodule
