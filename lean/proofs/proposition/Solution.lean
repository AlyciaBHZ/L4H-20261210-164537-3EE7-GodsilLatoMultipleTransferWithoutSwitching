import Target
import Transfer

/- Godsil and Lato, arXiv:2002.04666v2, Section 8.
   Prior affirmative answer by Xingkun Song, arXiv:2610.08333v1,
   Corollary 6.9. Here an explicit eleven-vertex witness is checked
   by splitting the first three coordinate columns into a stationary
   part and two rotations. The sums of the degrees of neighbors
   distinguish these vertices even after switching signs. -/
open ThreeTransfer

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨11, liftZ A, core, oriented, ?_, ?_⟩
  · unfold core
    decide
  · intro a ha b hb hne
    exact ⟨transfer ha hb hne, no_switch (distinct_score ha hb hne)⟩
