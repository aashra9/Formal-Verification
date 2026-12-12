module req_ack_arbiter_props (
    input logic clk
);
    logic rst_n;
    logic req0, req1, ack;
    logic gnt0, gnt1, busy;
    logic past_valid;
    initial past_valid = 1'b0;
    always @(posedge clk) past_valid <= 1'b1;

    // Assume one reset cycle at trace start, then released.
    always @(posedge clk) begin
        if (!past_valid) assume (!rst_n);
        else assume (rst_n);
    end

    req_ack_arbiter dut (
        .clk(clk), .rst_n(rst_n),
        .req0(req0), .req1(req1), .ack(ack),
        .gnt0(gnt0), .gnt1(gnt1), .busy(busy)
    );

    // Environment contract: ack completes an outstanding grant, and a client
    // holds its request until the grant completes.
    always @* begin
        if (rst_n) begin
            if (!(gnt0 || gnt1)) assume (!ack);
            if (gnt0) assume (req0);
            if (gnt1) assume (req1);
        end
    end

    always @(posedge clk) begin
        if (past_valid && $past(rst_n)) begin
            a_mutex: assert (!(gnt0 && gnt1));
            a_gnt_implies_req: assert ((!gnt0 || req0) && (!gnt1 || req1));
            a_no_spurious_grant: assert ((req0 || req1) || (!gnt0 && !gnt1));
            a_busy_matches_grant: assert (busy == (gnt0 || gnt1));
            if ($past(gnt0 && !ack)) a_grant_stable_until_ack: assert (gnt0);
            if ($past(gnt1 && !ack)) a_grant1_stable_until_ack: assert (gnt1);
            if ($past((gnt0 || gnt1) && ack)) a_ack_clears_grant: assert (!gnt0 && !gnt1);
            if ($past(!busy && req0)) a_priority: assert (gnt0);
            if ($past(!busy && !req0 && req1)) a_grant1_only_when_no_req0: assert (gnt1);
            c_single_gnt0: cover ($past(!busy && req0 && !req1) && gnt0);
            c_single_gnt1: cover ($past(!busy && !req0 && req1) && gnt1);
            c_contention_priority: cover ($past(!busy && req0 && req1) && gnt0);
            c_back_to_back: cover ($past(gnt0 && ack) && !busy);
            c_hold_until_ack: cover ($past(gnt0 && !ack) && gnt0);
        end
    end
endmodule
