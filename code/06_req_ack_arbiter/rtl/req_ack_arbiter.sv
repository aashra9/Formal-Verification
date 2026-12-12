module req_ack_arbiter (
    input  logic clk,
    input  logic rst_n,

    input  logic req0,
    input  logic req1,
    input  logic ack,

    output logic gnt0,
    output logic gnt1,
    output logic busy
);

    typedef enum logic [1:0] {
        IDLE  = 2'b00,
        GNT0  = 2'b01,
        GNT1  = 2'b10
    } state_t;

    state_t state;

    always_ff @(posedge clk) begin
        if (!rst_n) begin
            state <= IDLE;
        end else begin
            unique case (state)
                IDLE: begin
                    if (req0)
                        state <= GNT0;
                    else if (req1)
                        state <= GNT1;
                end
                GNT0: begin
                    if (ack)
                        state <= IDLE;
                end
                GNT1: begin
                    if (ack)
                        state <= IDLE;
                end
                default: state <= IDLE;
            endcase
        end
    end

    assign gnt0 = (state == GNT0);
    assign gnt1 = (state == GNT1);
    assign busy = (state != IDLE);

endmodule
