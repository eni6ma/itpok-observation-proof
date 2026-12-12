import RosarioWang.Algebra
import RosarioWang.Protocol
import RosarioWang.FiniteProbability
import RosarioWang.SecuritySketch

/-! Audit targets. After all proof holes are removed, check every exported final
theorem and its transitive dependencies. The present sketch has unfinished
security obligations and is expected to depend on `sorryAx` there. -/

#print axioms RosarioWang.gate_expansion
#print axioms RosarioWang.authenticated_batch_completeness
#print axioms RosarioWang.extractTrial_valid
#print axioms RosarioWang.protocol_complete
#print axioms RosarioWang.bad_accept_bound
#print axioms RosarioWang.extraction_gap
#print axioms RosarioWang.expected_queries_bound
#print axioms RosarioWang.perfect_full_view_simulation
