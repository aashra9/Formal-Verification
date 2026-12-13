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

    // Accept a new item when the skid slot is free, or when it is draining
    // into the output register this cycle (no bubble on release).
    assign in_ready = !skid_valid || out_ready;

    always_ff @(posedge clk) begin
        if (!rst_n) begin
            out_valid  <= 1'b0;
            out_data   <= '0;
            skid_valid <= 1'b0;
            skid_data  <= '0;
        end else if (!out_valid || out_ready) begin
            // Output register is empty or being drained: it can take the
            // skid entry, or a fresh input item.
            if (skid_valid) begin
                out_valid  <= 1'b1;
                out_data   <= skid_data;
                skid_valid <= in_valid && in_ready;  // refill while draining
                if (in_valid && in_ready)
                    skid_data <= in_data;
            end else if (in_valid && in_ready) begin
                out_valid <= 1'b1;
                out_data  <= in_data;
            end else begin
                out_valid <= 1'b0;
            end
        end else if (in_valid && in_ready) begin
            // Output stalled: park the item in the skid slot.
            skid_valid <= 1'b1;
            skid_data  <= in_data;
        end
    end

endmodule
