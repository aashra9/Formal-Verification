module strengthen_props (
    input logic clk
);
    logic rst_n;
    logic en;
    logic a, b;
    logic past_valid;

    initial past_valid = 1'b0;
    always @(posedge clk) past_valid <= 1'b1;

    // Assume one reset cycle at trace start, then released.
    always @(posedge clk) begin
        if (!past_valid) assume (!rst_n);
        else assume (rst_n);
    end

    toggle_pair dut (.clk(clk), .rst_n(rst_n), .en(en), .a(a), .b(b));

    always @(posedge clk) begin
        if (past_valid && $past(rst_n)) begin
            // True on every reachable state (there a == b), but not
            // 1-inductive: the unreachable state (a,b) = (0,1) satisfies
            // this property and toggles into (1,0), which violates it.
            a_weak: assert (!a || b);
`ifdef STRENGTHEN
            // Supporting invariant. smtbmc assumes every assertion in the
            // induction hypothesis, so adding an inductive helper makes the
            // weak property provable.
            a_support: assert (a == b);
`endif
            c_pair: cover (a && b);
        end
    end
endmodule
