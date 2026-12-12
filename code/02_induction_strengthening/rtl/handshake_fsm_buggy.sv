module handshake_fsm_buggy (
    input  logic clk,
    input  logic rst_n,
    input  logic start,
    output logic req,
    output logic gnt,
    output logic busy
);
    typedef enum logic [1:0] {IDLE=2'b00, REQ=2'b01, GNT=2'b10} state_t;
    state_t state;
    always_ff @(posedge clk) begin
        if (!rst_n) state <= IDLE;
        else begin
            unique case (state)
                IDLE: if (start) state <= REQ;
                REQ:  state <= GNT;
                GNT:  state <= IDLE;
                default: state <= IDLE;
            endcase
        end
    end
    // Bug: req is asserted in GNT state too.
    assign req  = (state == REQ) || (state == GNT);
    assign gnt  = (state == GNT);
    assign busy = (state != IDLE);
endmodule
