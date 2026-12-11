module

public import Descent.Core.Context
public import Descent.Core.Cube
public import Descent.Core.Defect
public import Descent.Core.Field
public import Descent.Core.Gauge
public import Descent.Core.Hierarchy
public import Descent.Core.Higher
public import Descent.Geometry.Chambers
public import Descent.Geometry.Definiteness
public import Descent.Geometry.Kernels
public import Descent.Models.Arithmetic
public import Descent.Models.Chain
public import Descent.Models.Diamond
public import Descent.Models.DiamondCode
public import Descent.Models.Square
public import Descent.Realization.Amalgam
public import Descent.Realization.Envelope
public import Descent.Realization.FiniteGibbs
public import Descent.Realization.Incidence
public import Descent.Realization.Overlap
public import Descent.Realization.Realizable
public import Descent.Realization.Recognition
public import Descent.Realization.Restriction
public import Descent.Reconstruction.Normalization
public import Descent.Reconstruction.Restricted

/-!
# Status manifest

Every load-bearing claim `README.md` makes about the mathematics is restated
here as an `example` with an explicit type. Renaming, weakening, or deleting a
result breaks this file, which is what makes stale prose detectable.

No library module imports this file; only the root `Descent` aggregator
does, so the manifest compiles with every build.
-/

@[expose] public section

namespace Descent.Status

variable {R A : Type*} [Lattice R] [AddCommGroup A]

/-! ## Defect (milestone M0)

The claims below correspond to the "Defect" section of `README.md`.
-/

/-- README: the defect is the exact correction to the valuation identity. -/
example (K : ContextField R A) (a b : R) :
    K a + K b = K (a ⊓ b) + K (a ⊔ b) + defect K a b := by
  rw [defect_def]
  abel

/-- README: the defect is symmetric. -/
example (K : ContextField R A) (a b : R) : defect K a b = defect K b a :=
  defect_comm K a b

/-- README: the defect vanishes on comparable contexts. -/
example (K : ContextField R A) {a b : R} (h : Comparable a b) : defect K a b = 0 :=
  Comparable.defect_eq_zero K h

/-- README: the defect is additive in the field. -/
example (K K' : ContextField R A) (a b : R) :
    defect (K + K') a b = defect K a b + defect K' a b :=
  defect_add K K' a b

/-- README: the defect commutes with scalars. -/
example {S : Type*} [Monoid S] [DistribMulAction S A]
    (s : S) (K : ContextField R A) (a b : R) :
    defect (s • K) a b = s • defect K a b :=
  defect_smul s K a b

/-- README: the defect is natural in the context system. -/
example {R' : Type*} [Lattice R'] (f : LatticeHom R R') (K : ContextField R' A) (a b : R) :
    defect (K ∘ f) a b = defect K (f a) (f b) :=
  defect_comp f K a b

/-! ## Gauge (milestone M1)

The claims below correspond to the "Gauge" section of `README.md`. The
normalization lemmas M1 also asked for are covered by the milestone M3
sections below.
-/

/-- README: the gauge freedom is the kernel of the defect operator, and it is
a subgroup of the fields. -/
example : AddSubgroup (ContextField R A) := gauge R A

/-- README: gauge elements are exactly the valuations. -/
example (K : ContextField R A) : K ∈ gauge R A ↔ IsValuation K :=
  mem_gauge_iff

/-- README: two fields have the same defect exactly when they differ by a
gauge element. -/
example (K K' : ContextField R A) : DefectEquiv K K' ↔ K - K' ∈ gauge R A :=
  defectEquiv_iff_sub_mem_gauge

/-- README: pairwise defect data determines the field modulo gauge, and no
more --- the induced map on the observable quotient is injective. -/
example : Function.Injective (Observable.defect : Observable R A → _) :=
  Observable.defect_injective

/-! ## Cubes (milestone M2)

The claims below correspond to the "Cubes" section of `README.md`. Until the
bridge to the pairwise defect, they are stated over `SemilatticeSup` alone:
the cube layer consumes no meet.
-/

section Cube

variable {S B : Type*} [SemilatticeSup S] [AddCommGroup B]

/-- README: the mixed difference is the iterated difference operator. -/
example (a : S) (l : List S) (K : ContextField S B) :
    mixedDiff (a :: l) K = supDiff a (mixedDiff l K) :=
  mixedDiff_cons a l K

/-- README: difference operators commute. -/
example (a b : S) (K : ContextField S B) :
    supDiff a (supDiff b K) = supDiff b (supDiff a K) :=
  supDiff_comm a b K

/-- README: the mixed difference is permutation invariant. -/
example {l l' : List S} (h : l.Perm l') (K : ContextField S B) :
    mixedDiff l K = mixedDiff l' K :=
  mixedDiff_perm h K

/-- README: comparable directions collapse the cube one order, up to sign. -/
example {a b : S} (h : a ≤ b) (l : List S) (K : ContextField S B) :
    mixedDiff (a :: b :: l) K = -mixedDiff (a :: l) K :=
  mixedDiff_cons_cons_of_le h l K

/-- README: a direction contained in the base collapses the cube there. -/
example {a c : S} {l : List S} (ha : a ∈ l) (hc : a ≤ c) (K : ContextField S B) :
    mixedDiff l K c = 0 :=
  mixedDiff_apply_eq_zero_of_le ha hc K

/-- README: a direction that moves the field nowhere kills every cube through
it. -/
example {a : S} {K : ContextField S B} (h : supDiff a K = 0) {l : List S}
    (ha : a ∈ l) : mixedDiff l K = 0 :=
  mixedDiff_eq_zero_of_supDiff_eq_zero h ha

/-- README: inclusion--exclusion over the vertices of the comparison cube. -/
example (l : List S) (K : ContextField S B) (c : S) :
    mixedDiff l K c
      = (l.sublists'.map fun t =>
          ((-1 : ℤ) ^ (l.length + t.length)) • K (t.foldr (· ⊔ ·) c)).sum :=
  mixedDiff_eq_sum_sublists' l K c

/-- README: the mixed difference is additive in the field. -/
example (l : List S) (K K' : ContextField S B) :
    mixedDiff l (K + K') = mixedDiff l K + mixedDiff l K' :=
  mixedDiff_add l K K'

/-- README: the mixed difference is natural in the context system. -/
example {S' : Type*} [SemilatticeSup S'] (f : SupHom S S') (K : ContextField S' B)
    (l : List S) : mixedDiff l (K ∘ f) = mixedDiff (l.map f) K ∘ f :=
  mixedDiff_comp f K l

end Cube

/-- README: the pairwise defect is the order-2 mixed difference based at the
meet, up to the fixed sign. -/
example (K : ContextField R A) (a b : R) :
    mixedDiff [a, b] K (a ⊓ b) = -defect K a b :=
  mixedDiff_pair_inf K a b

/-- README: at an arbitrary base the order-2 mixed difference is a translated
pairwise defect plus a base-point correction. -/
example (K : ContextField R A) (a b c : R) :
    mixedDiff [a, b] K c + defect K (c ⊔ a) (c ⊔ b)
      = K c - K ((c ⊔ a) ⊓ (c ⊔ b)) :=
  mixedDiff_pair_add_defect K a b c

/-! ## Chain contexts (models)

The claims below correspond to the "Models" section of `README.md`.
-/

/-- README: on a chain every field is a valuation. -/
example {R' : Type*} [LinearOrder R'] (K : ContextField R' A) : IsValuation K :=
  isValuation_of_linearOrder K

/-- README: on a chain the observable quotient is a point. -/
example {R' : Type*} [LinearOrder R'] : Subsingleton (Observable R' A) :=
  inferInstance

/-- README: the height field on the three-element chain carries no pairwise
defect data. -/
example : DefectEquiv Chain.height 0 :=
  Chain.defectEquiv_height_zero

/-- README: the `[1, 2]` cube is degenerate and its order-2 mixed difference
is a retained signed first-order difference. -/
example : mixedDiff [1, 2] Chain.height = -supDiff 1 Chain.height :=
  Chain.mixedDiff_height_pair

/-- README: mixed differences along a raw direction list do not descend
through the pairwise gauge. -/
example :
    mixedDiff [1, 2] Chain.height
      ≠ mixedDiff [1, 2] (0 : ContextField (Fin 3) ℤ) :=
  Chain.mixedDiff_height_ne

/-! ## Restricted observation (milestone M3)

The claims below correspond to the "Restricted observation" section of
`README.md`.
-/

/-- README: the restricted kernel always contains the gauge. -/
example (S : Set (R × R)) : gauge R A ≤ gaugeOn S A :=
  gauge_le_gaugeOn S

/-- README: shrinking the observed family enlarges the kernel. -/
example {S T : Set (R × R)} (h : S ⊆ T) : gaugeOn T A ≤ gaugeOn S A :=
  gaugeOn_antitone h

/-- README: on a family of comparable pairs the restriction map is zero, so
its kernel is everything. -/
example {S : Set (R × R)} (h : ∀ p ∈ S, Comparable p.1 p.2) :
    gaugeOn S A = ⊤ :=
  gaugeOn_eq_top_of_comparable h

/-- README: the defect field is carried entirely by the incomparable pairs. -/
example {S : Set (R × R)} (h : {p : R × R | ¬Comparable p.1 p.2} ⊆ S) :
    ObservationallyComplete S A :=
  observationallyComplete_of_incomparable_subset h

/-- README: a family is observationally complete exactly when its restricted
datum is injective on the observable quotient --- it recovers `[K]`, and no
family recovers more. -/
example {S : Set (R × R)} :
    ObservationallyComplete S A
      ↔ Function.Injective (Observable.defectOn S : Observable R A → S → A) :=
  observationallyComplete_iff_injective

/-- README: completeness survives enlarging the family. -/
example {S T : Set (R × R)} (hST : S ⊆ T) (h : ObservationallyComplete S A) :
    ObservationallyComplete T A :=
  h.mono hST

/-! ## Normalization (milestone M3)

The claims below correspond to the "Normalization" section of `README.md`.
-/

/-- README: `T` is adequate when class together with the values on `T`
determines the field --- adequacy is stated as injectivity of a named
datum. -/
example {T : Set R} (h : AdequateOn T A) {K K' : ContextField R A}
    (hcl : Observable.mk K = Observable.mk K')
    (hres : T.domRestrict K = T.domRestrict K') : K = K' :=
  h (Prod.ext hcl hres)

/-- README: `T` is adequate exactly when no nonzero valuation vanishes on
`T`. -/
example {T : Set R} :
    AdequateOn T A
      ↔ ∀ K : ContextField R A, IsValuation K → T.domRestrict K = 0 → K = 0 :=
  adequateOn_iff_eq_zero

/-- README: enlarging the normalization datum preserves adequacy. -/
example {T T' : Set R} (h : T ⊆ T') (hT : AdequateOn T A) : AdequateOn T' A :=
  hT.mono h

/-- README: the full value restriction is always adequate. -/
example : AdequateOn (Set.univ : Set R) A :=
  adequateOn_univ

/-! ## Chain contexts under restriction (milestone M3) -/

/-- README: on a chain every family of squares is observationally complete
--- completeness is relative to the gauge, and the chain gauge forgets
everything. -/
example {R' : Type*} [LinearOrder R'] (S : Set (R' × R')) :
    ObservationallyComplete S A :=
  observationallyComplete_of_linearOrder S

/-- README: on a chain, for a nontrivial target, only the full value
restriction is adequate. -/
example {R' : Type*} [LinearOrder R'] [Nontrivial A] {T : Set R'} :
    AdequateOn T A ↔ T = Set.univ :=
  adequateOn_iff_of_linearOrder

/-! ## The square (milestone M3)

The claims below correspond to the square paragraph of the "Models" section
of `README.md`.
-/

/-- README: on the square the valuation law is one relation. -/
example {K : ContextField Square A} :
    IsValuation K ↔ K Square.left + K Square.right = K ⊥ + K ⊤ :=
  Square.isValuation_iff

/-- README: for a nontrivial target the valuation law has strict failures on
the square. -/
example [Nontrivial A] : ∃ K : ContextField Square A, ¬IsValuation K :=
  Square.exists_not_isValuation

/-- README: one square suffices --- the singleton family is complete, with no
hypothesis on the target. -/
example :
    ObservationallyComplete
      ({(Square.left, Square.right)} : Set (Square × Square)) A :=
  Square.observationallyComplete_singleton

/-- README: sharp completeness on the square, for a nontrivial target --- a
family is complete exactly when it observes the one nondegenerate square, in
either order. -/
example [Nontrivial A] {S : Set (Square × Square)} :
    ObservationallyComplete S A
      ↔ (Square.left, Square.right) ∈ S ∨ (Square.right, Square.left) ∈ S :=
  Square.observationallyComplete_iff

/-- README: any single context may be left unnormalized. -/
example (r : Square) : AdequateOn ({r}ᶜ : Set Square) A :=
  Square.adequateOn_compl_singleton r

/-- README: sharp normalization on the square, for a nontrivial target --- a
value restriction is adequate exactly when it misses at most one context. -/
example [Nontrivial A] {T : Set Square} :
    AdequateOn T A ↔ Tᶜ.Subsingleton :=
  Square.adequateOn_iff

/-- README: reconstruction on the square is an explicit formula. -/
example (K : ContextField Square A) :
    Square.reconstruct (K ⊥) (K Square.left) (K Square.right)
      (defect K Square.left Square.right) = K :=
  Square.reconstruct_defect K

/-! ## Weighted realization (milestone M4)

The claims below correspond to the "Realization" section of `README.md`.
-/

variable {Ω : Type*} [DecidableEq Ω] (X : FiniteGibbs R Ω)

/-- README: the state map of a realization is a lattice homomorphism into
finite sets --- meet is intersection, join is union. -/
example (a b : R) :
    X.states (a ⊓ b) = X.states a ∩ X.states b
      ∧ X.states (a ⊔ b) = X.states a ∪ X.states b :=
  ⟨X.states_inf a b, X.states_sup a b⟩

/-- README: state spaces are nonempty, so the partition function is positive
and its logarithm is literal. -/
example (r : R) : 0 < X.partition r :=
  X.partition_pos r

/-- README: zero energy realizes the counting measure. -/
example (states : R → Finset Ω) (h : ∀ r, (states r).Nonempty)
    (hinf : ∀ a b, states (a ⊓ b) = states a ∩ states b)
    (hsup : ∀ a b, states (a ⊔ b) = states a ∪ states b) (r : R) :
    (FiniteGibbs.counting states h hinf hsup).partition r = (states r).card :=
  FiniteGibbs.partition_counting states h hinf hsup r

/-- README: the additive law --- the partition function of every realization
is in the gauge. -/
example : X.partition ∈ gauge R ℝ :=
  X.partition_mem_gauge

/-- README: the recognition identity --- the defect of the log-partition is
the logarithm of the multiplicativity ratio of the partition function. -/
example (a b : R) :
    defect X.logPartition a b =
      Real.log (X.partition a * X.partition b /
        (X.partition (a ⊓ b) * X.partition (a ⊔ b))) :=
  X.defect_logPartition a b

/-- README: the exact multiplicative correction --- the product of partition
functions across a square is the product at meet and join plus the masses of
the two state-space differences. -/
example (a b : R) :
    X.partition a * X.partition b
      = X.partition (a ⊓ b) * X.partition (a ⊔ b)
        + X.mass (X.states a \ X.states b) * X.mass (X.states b \ X.states a) :=
  X.partition_mul_partition a b

/-- README: the universal sign --- the defect of a log-partition is
nonnegative. -/
example (a b : R) : 0 ≤ defect X.logPartition a b :=
  X.defect_logPartition_nonneg a b

/-- README: the defect of the log-partition vanishes at a square exactly
when the partition function multiplies across it. -/
example {a b : R} :
    defect X.logPartition a b = 0 ↔
      X.partition a * X.partition b =
        X.partition (a ⊓ b) * X.partition (a ⊔ b) :=
  X.defect_logPartition_eq_zero_iff_mul

/-- README: the sharp vanishing law --- zero defect at a square is exactly
nested state spaces. -/
example {a b : R} :
    defect X.logPartition a b = 0 ↔
      X.states a ⊆ X.states b ∨ X.states b ⊆ X.states a :=
  X.defect_logPartition_eq_zero_iff_subset

/-- README: the log-partition is a valuation exactly when every pair of
state spaces is nested. -/
example :
    IsValuation X.logPartition ↔
      ∀ a b, X.states a ⊆ X.states b ∨ X.states b ⊆ X.states a :=
  X.isValuation_logPartition_iff

/-- README: zero defect is degenerate --- it forces the partition function
at the meet to agree with one of the sides. -/
example {a b : R} (h : defect X.logPartition a b = 0) :
    X.partition (a ⊓ b) = X.partition a ∨ X.partition (a ⊓ b) = X.partition b :=
  X.partition_inf_eq_of_defect_eq_zero h

/-- README: log-partitions are monotone fields. -/
example : Monotone X.logPartition :=
  X.logPartition_mono

/-- README: shifting the energy zero point is gauge. -/
example (c : ℝ) : DefectEquiv (X.shift c).logPartition X.logPartition :=
  X.defectEquiv_logPartition_shift c

/-- README: pulling a realization back along a lattice homomorphism pulls
the defect observable back with it. -/
example {R' : Type*} [Lattice R'] (f : LatticeHom R' R) (a b : R') :
    defect (X.comap f).logPartition a b = defect X.logPartition (f a) (f b) :=
  X.defect_logPartition_comap f a b

/-- README: the disjoint sum of realizations adds partition functions. -/
example {Ψ : Type*} [DecidableEq Ψ] (Y : FiniteGibbs R Ψ) (r : R) :
    (X.disjSum Y).partition r = X.partition r + Y.partition r :=
  X.partition_disjSum Y r

/-- README: a non-monotone field on the two-element chain is the
log-partition of no realization, over any state carrier. -/
example :
    ∃ K : ContextField Bool ℝ,
      ∀ {Ω' : Type*} [DecidableEq Ω'] (X' : FiniteGibbs Bool Ω'),
        X'.logPartition ≠ K :=
  FiniteGibbs.exists_not_logPartition

/-- README: the defect of the overlap realization's log-partition at the
nondegenerate square is exactly `log (4 / 3)`. -/
example :
    defect Square.overlap.logPartition Square.left Square.right
      = Real.log (4 / 3) :=
  Square.defect_logPartition_overlap

/-- README: so the universal sign is strict, and the overlap log-partition
is not a valuation. -/
example : 0 < defect Square.overlap.logPartition Square.left Square.right :=
  Square.defect_logPartition_overlap_pos

example : ¬IsValuation Square.overlap.logPartition :=
  Square.not_isValuation_logPartition_overlap

/-- README: a field on the square with negative defect is the log-partition
of no realization, over any state carrier. -/
example :
    ∃ K : ContextField Square ℝ,
      ∀ {Ω' : Type*} [DecidableEq Ω'] (X' : FiniteGibbs Square Ω'),
        X'.logPartition ≠ K :=
  Square.exists_not_logPartition

/-! ## Realizability (milestone M5)

The claims below correspond to the "Realizability" section of `README.md`.
-/

/-- README: realizable fields are monotone. -/
example {K : ContextField R ℝ} (h : Realizable K) : Monotone K :=
  h.monotone

/-- README: realizable fields are exponentially valuations. -/
example {K : ContextField R ℝ} (h : Realizable K) : IsValuation (Real.exp ∘ K) :=
  h.isValuation_exp

/-- README: realizable fields have nonnegative defect. -/
example {K : ContextField R ℝ} (h : Realizable K) (a b : R) : 0 ≤ defect K a b :=
  h.defect_nonneg a b

/-- README: on the minimal chain, realizability is exactly the order
condition. -/
example {K : ContextField Bool ℝ} : Realizable K ↔ K false ≤ K true :=
  realizable_bool_iff

/-- README: on the square, realizability is exactly order plus algebra ---
monotone and exponentially a valuation. -/
example {K : ContextField Square ℝ} :
    Realizable K ↔ Monotone K ∧ IsValuation (Real.exp ∘ K) :=
  Square.realizable_iff

/-- README: on the square, the defect datum of any field is its single
value at the nondegenerate square. -/
example (K : ContextField Square A) :
    defect K = Square.defectData (defect K Square.left Square.right) :=
  Square.defect_eq_defectData K

/-- README: defect realizability on the square is sharp --- exactly the
nonnegative single values. -/
example {D : Square → Square → ℝ} :
    DefectRealizable D ↔ ∃ d : ℝ, 0 ≤ d ∧ D = Square.defectData d :=
  Square.defectRealizable_iff

/-- README: every nonnegative value is realized by an explicit field with
that defect. -/
example {d : ℝ} (hd : 0 ≤ d) : Realizable (Square.defectField d) :=
  Square.realizable_defectField hd

example (d : ℝ) : defect (Square.defectField d) Square.left Square.right = d :=
  Square.defect_defectField d

/-- README: negative values are rejected over any state carrier. -/
example {d : ℝ} (hd : d < 0) {Ω' : Type*} [DecidableEq Ω'] (X' : FiniteGibbs Square Ω') :
    defect X'.logPartition ≠ Square.defectData d :=
  Square.defectData_not_defect_logPartition hd X'

/-- README: on the chain `ℝ`, the identity field is the log-partition of no
realization over any state carrier. -/
example {Ω' : Type*} [DecidableEq Ω'] (X' : FiniteGibbs ℝ Ω') :
    X'.logPartition ≠ id :=
  id_not_logPartition X'

/-- README: monotonicity and the exponential valuation law do not
characterize realizability in general --- finiteness is a separate axis. -/
example : ∃ K : ContextField ℝ ℝ, Monotone K ∧ IsValuation (Real.exp ∘ K) ∧ ¬Realizable K :=
  exists_monotone_isValuation_not_realizable

/-- README: the field datum determines the partition function. -/
example {Ω' Ψ' : Type*} [DecidableEq Ω'] [DecidableEq Ψ']
    {X' : FiniteGibbs R Ω'} {Y' : FiniteGibbs R Ψ'}
    (h : X'.logPartition = Y'.logPartition) : X'.partition = Y'.partition :=
  partition_eq_of_logPartition_eq h

/-- README: the field datum does not determine the realization. -/
example : ∃ X X' : FiniteGibbs Bool (Fin 2), X.logPartition = X'.logPartition ∧ X ≠ X' :=
  exists_logPartition_eq_of_ne

/-- README: defect data does not determine the field, even within the
realizable class. -/
example :
    ∃ X X' : FiniteGibbs Bool (Fin 2),
      DefectEquiv X.logPartition X'.logPartition ∧ X.logPartition ≠ X'.logPartition :=
  exists_defectEquiv_logPartition_ne

/-! ## Kernel geometry (milestone M6)

The claims below correspond to the "Kernel geometry" section of `README.md`.
-/

/-- README: the chamber wall is exact --- the sign chambers meet precisely
in the gauge. -/
example {A : Type*} [AddCommGroup A] [PartialOrder A] {K : ContextField R A} :
    Submodular K ∧ Supermodular K ↔ IsValuation K :=
  submodular_and_supermodular_iff

/-- README: negation exchanges the chambers. -/
example {A : Type*} [AddCommGroup A] [PartialOrder A] [AddLeftMono A]
    {K : ContextField R A} : Submodular (-K) ↔ Supermodular K :=
  submodular_neg_iff

/-- README: each chamber is closed under addition and nonnegative
scaling. -/
example {K K' : ContextField R ℝ} (h : Submodular K) (h' : Submodular K') :
    Submodular (K + K') :=
  h.add h'

example {K : ContextField R ℝ} {c : ℝ} (hc : 0 ≤ c) (h : Submodular K) :
    Submodular (c • K) :=
  h.smul hc

/-- README: on the square the chamber map is one coordinate --- the sign of
the single defect value --- and the chambers cover every field. -/
example {K : ContextField Square ℝ} :
    Submodular K ↔ 0 ≤ defect K Square.left Square.right :=
  Square.submodular_iff

example (K : ContextField Square ℝ) : Submodular K ∨ Supermodular K :=
  Square.submodular_or_supermodular K

/-- README: no universal sign --- an explicit field with defects of both
signs. -/
example : ∃ K : ContextField (Bool × Square) ℝ, ¬Submodular K ∧ ¬Supermodular K :=
  exists_not_submodular_not_supermodular

/-- README: the sampled defect matrix is gauge-invariant --- an observable
of the defect class. -/
example {ι : Type*} {K K' : ContextField R ℝ} (h : DefectEquiv K K') (r : ι → R) :
    defectMatrix K r = defectMatrix K' r :=
  defectMatrix_eq_of_defectEquiv h r

example {ι : Type*} {K G : ContextField R ℝ} (hG : IsValuation G) (r : ι → R) :
    defectMatrix (K + G) r = defectMatrix K r :=
  defectMatrix_add_of_isValuation hG r

/-- README: the raw defect matrix is positive semidefinite exactly when it
vanishes, and likewise its negation. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ContextField R ℝ} {r : ι → R} :
    (defectMatrix K r).PosSemidef ↔ defectMatrix K r = 0 :=
  posSemidef_defectMatrix_iff

example {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ContextField R ℝ} {r : ι → R} :
    (-defectMatrix K r).PosSemidef ↔ defectMatrix K r = 0 :=
  posSemidef_neg_defectMatrix_iff

/-- README: the derived kernels differ by exactly twice the defect. -/
example (K : ContextField R ℝ) (a b : R) :
    meetKernel K a b - joinKernel K a b = 2 * defect K a b :=
  meetKernel_sub_joinKernel K a b

/-- README: the triangle slack of the join kernel decomposes exactly into a
defect value at a derived square plus two order gaps. -/
example (K : ContextField R ℝ) (a b c : R) :
    joinKernel K a b + joinKernel K b c - joinKernel K a c
      = 2 * defect K (a ⊔ b) (b ⊔ c) + 2 * (K (a ⊔ b ⊔ c) - K (a ⊔ c))
        + 2 * (K ((a ⊔ b) ⊓ (b ⊔ c)) - K b) :=
  joinKernel_triangle_decomposition K a b c

/-- README: conditional negativity is exactly positive semidefiniteness of
the centered Gram kernel, for any symmetric kernel with vanishing base
diagonal entry. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) {i₀ : ι} (h0 : M i₀ i₀ = 0) :
    CondNegSemidef M ↔ (centeredGram M i₀).PosSemidef :=
  condNegSemidef_iff_posSemidef_centeredGram hM h0

/-- README: at the essential two-point sample, conditional negativity of
the defect matrix detects the submodular chamber exactly. -/
example {K : ContextField Square ℝ} :
    CondNegSemidef (defectMatrix K ![Square.left, Square.right]) ↔ Submodular K :=
  Square.condNegSemidef_defectMatrix_pair_iff

/-- README: at the full four-context sample it collapses to the chamber
wall --- the sampled datum decides which geometry is visible. -/
example {K : ContextField Square ℝ} :
    CondNegSemidef (defectMatrix K ![⊥, Square.left, Square.right, ⊤])
      ↔ IsValuation K :=
  Square.condNegSemidef_defectMatrix_square_iff

/-- README: on any sample containing a least context, conditional
negativity of the defect matrix forces it to vanish. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ContextField R ℝ} {r : ι → R}
    {i₀ : ι} (hbase : ∀ i, r i₀ ≤ r i) :
    CondNegSemidef (defectMatrix K r) ↔ defectMatrix K r = 0 :=
  condNegSemidef_defectMatrix_iff_of_base hbase

/-- README: the derived kernels consume the field, not its defect
observable --- shifting by a valuation moves both by exactly its span. -/
example {G : ContextField R ℝ} (hG : IsValuation G) (K : ContextField R ℝ) (a b : R) :
    joinKernel (K + G) a b = joinKernel K a b + (G (a ⊔ b) - G (a ⊓ b)) :=
  joinKernel_add_of_isValuation hG K a b

example {G : ContextField R ℝ} (hG : IsValuation G) (K : ContextField R ℝ) (a b : R) :
    meetKernel (K + G) a b = meetKernel K a b + (G (a ⊔ b) - G (a ⊓ b)) :=
  meetKernel_add_of_isValuation hG K a b

/-- README: the induced geometry is representative-dependent --- on a
chain, defect-equivalent monotone fields with different join kernels
exist. -/
example :
    ∃ K K' : ContextField Bool ℝ, DefectEquiv K K' ∧ Monotone K ∧ Monotone K' ∧
      joinKernel K ≠ joinKernel K' :=
  exists_defectEquiv_monotone_joinKernel_ne

/-- README: a monotone submodular field generates a pseudometric from the
field as datum --- its distance is the join kernel; dually for the
supermodular chamber. -/
noncomputable example {K : ContextField R ℝ} (hs : Submodular K) (hK : Monotone K) :
    PseudoMetricSpace R :=
  hs.pseudoMetricSpace hK

example {K : ContextField R ℝ} (hs : Submodular K) (hK : Monotone K) :
    (hs.pseudoMetricSpace hK).toDist.dist = joinKernel K :=
  rfl

example {K : ContextField R ℝ} (hs : Supermodular K) (hK : Monotone K) :
    (hs.pseudoMetricSpace hK).toDist.dist = meetKernel K :=
  rfl

/-- README: the sign hypothesis is necessary --- a monotone field outside
the chamber breaks the triangle inequality. -/
example :
    ∃ K : ContextField Square ℝ, Monotone K ∧
      ¬joinKernel K Square.left Square.right
        ≤ joinKernel K Square.left ⊥ + joinKernel K ⊥ Square.right :=
  exists_monotone_joinKernel_triangle_fails

/-- README: log-partitions lie in the submodular chamber, so every finite
Gibbs realization induces a pseudometric on its context lattice from its
log-partition representative. -/
example : Submodular X.logPartition :=
  X.submodular_logPartition

example : (X.pseudoMetricSpace).toDist.dist = joinKernel X.logPartition :=
  rfl

/-- README: the energy zero point is normalization enough --- shifting the
energy does not move the induced kernel. -/
example (c : ℝ) :
    joinKernel (X.shift c).logPartition = joinKernel X.logPartition :=
  X.joinKernel_logPartition_shift c

/-! ## Concrete carriers (milestone M7)

The claims below correspond to the "Concrete carriers" section of
`README.md`.
-/

/-- README: the meet side of the divisor system is exact --- divisors of
the gcd are the shared divisors. -/
example (a b : Arith) :
    Arith.divisorSet (a ⊓ b) = Arith.divisorSet a ∩ Arith.divisorSet b :=
  Arith.divisorSet_inf a b

/-- README: the join side fails exactly off comparability, the lcm itself
witnessing the gap. -/
example (a b : Arith) :
    Arith.divisorSet a ∪ Arith.divisorSet b ⊆ Arith.divisorSet (a ⊔ b) :=
  Arith.divisorSet_union_subset a b

example {a b : Arith} (h : ¬Comparable a b) :
    Arith.divisorSet a ∪ Arith.divisorSet b ⊂ Arith.divisorSet (a ⊔ b) :=
  Arith.divisorSet_sup_ssubset h

/-- README: the divisor count is monotone and supermodular, and its defect
is the measured failure of the join side. -/
example : Monotone Arith.divisorCount :=
  Arith.monotone_divisorCount

example : Supermodular Arith.divisorCount :=
  Arith.supermodular_divisorCount

example (a b : Arith) :
    defect Arith.divisorCount a b
      = ((Arith.divisorSet a ∪ Arith.divisorSet b).card : ℝ)
        - ((Arith.divisorSet (a ⊔ b)).card : ℝ) :=
  Arith.defect_divisorCount a b

/-- README: the chamber wall is hit exactly at comparability. -/
example {a b : Arith} : defect Arith.divisorCount a b = 0 ↔ Comparable a b :=
  Arith.defect_divisorCount_eq_zero_iff

example {a b : Arith} : defect Arith.divisorCount a b < 0 ↔ ¬Comparable a b :=
  Arith.defect_divisorCount_neg_iff

open scoped symmDiff in
/-- README: the M6 kernel of the supermodular chamber is the divisor
symmetric-difference distance, and separation makes it a genuine metric:
zero distance forces equal contexts. -/
example (a b : Arith) :
    meetKernel Arith.divisorCount a b
      = ((Arith.divisorSet a ∆ Arith.divisorSet b).card : ℝ) :=
  Arith.meetKernel_divisorCount a b

example {a b : Arith} (h : meetKernel Arith.divisorCount a b = 0) : a = b :=
  Arith.eq_of_meetKernel_divisorCount_eq_zero h

noncomputable example : MetricSpace Arith :=
  Arith.divisorMetric

example :
    Arith.divisorMetric.toPseudoMetricSpace.toDist.dist
      = meetKernel Arith.divisorCount :=
  Arith.dist_divisorMetric

/-- README: divisor counts factor exactly through gcd and lcm, so the log
divisor count is a monotone valuation --- in the gauge, invisible to every
defect datum. -/
example (a b : Arith) :
    Arith.divisorCount (a ⊓ b) * Arith.divisorCount (a ⊔ b)
      = Arith.divisorCount a * Arith.divisorCount b :=
  Arith.divisorCount_inf_mul_sup a b

example : Monotone Arith.logDivisorCount :=
  Arith.monotone_logDivisorCount

example : Arith.logDivisorCount ∈ gauge Arith ℝ :=
  Arith.logDivisorCount_mem_gauge

/-- README: yet it is the log-partition of no finite Gibbs realization
over any state carrier --- M5's algebraic compatibility obstruction made
concrete. -/
example {Ω' : Type*} [DecidableEq Ω'] (X' : FiniteGibbs Arith Ω') :
    X'.logPartition ≠ Arith.logDivisorCount :=
  Arith.not_logPartition_logDivisorCount X'

example : ¬Realizable Arith.logDivisorCount :=
  Arith.not_realizable_logDivisorCount

/-- README: no defect-only observation decides realizability --- the zero
field carries identical defect data and is realizable. -/
example : DefectEquiv (0 : ContextField Arith ℝ) Arith.logDivisorCount :=
  Arith.defectEquiv_zero_logDivisorCount

example : Realizable (0 : ContextField Arith ℝ) :=
  realizable_zero

example :
    ∃ K K' : ContextField Arith ℝ,
      DefectEquiv K K' ∧ Realizable K ∧ ¬Realizable K' :=
  Arith.exists_defectEquiv_realizable_not_realizable

/-! ## Order separation

The claims below correspond to the "Order separation" section of
`README.md`.
-/

/-- README: on a degenerate triple the order-3 defect is a pairwise defect
of the surviving pair --- never raw field data. -/
example (K : ContextField R A) {a b : R} (h : a ≤ b) (c : R) :
    defect3 K a b c = defect K b c :=
  defect3_of_le K h c

example (K : ContextField R A) (a c : R) : defect3 K a a c = defect K a c :=
  defect3_self K a c

/-- README: so it vanishes identically on chains, identifying the
defect-equivalent fields that raw mixed differences separate. -/
example {C : Type*} [LinearOrder C] (K : ContextField C A) (a b c : C) :
    defect3 K a b c = 0 :=
  defect3_eq_zero_of_linearOrder K a b c

example :
    mixedDiff [1, 2] Chain.height ≠ mixedDiff [1, 2] (0 : ContextField (Fin 3) ℤ) :=
  Chain.mixedDiff_height_ne

example : defect3 Chain.height = defect3 (0 : ContextField (Fin 3) ℤ) :=
  Chain.defect3_height_eq

/-- README: isolation --- the raw order-3 mixed difference is exactly face
defects, minus the order-3 defect, plus a base-point residue that
vanishes at the meet base. -/
example (K : ContextField R A) (a b c r : R) :
    mixedDiff [a, b, c] K r + defect3 K (r ⊔ a) (r ⊔ b) (r ⊔ c)
      = defect K (r ⊔ a) (r ⊔ b) + defect K (r ⊔ a) (r ⊔ c)
        + defect K (r ⊔ b) (r ⊔ c)
        + (K ((r ⊔ a) ⊓ (r ⊔ b) ⊓ (r ⊔ c)) - K r) :=
  mixedDiff_triple_add_defect3 K a b c r

example (K : ContextField R A) (a b c : R) :
    mixedDiff [a, b, c] K (a ⊓ b ⊓ c)
      = defect K a b + defect K a c + defect K b c - defect3 K a b c :=
  mixedDiff_triple_inf K a b c

/-- README: the exact gauge law --- additive in the field, so invariant
exactly under shifts with vanishing order-3 defect. -/
example (K K' : ContextField R A) (a b c : R) :
    defect3 (K + K') a b c = defect3 K a b c + defect3 K' a b c :=
  defect3_add K K' a b c

example {G : ContextField R A} (hG : ∀ a b c, defect3 G a b c = 0)
    (K : ContextField R A) (a b c : R) :
    defect3 (K + G) a b c = defect3 K a b c :=
  defect3_add_of_eq_zero hG K a b c

/-- README: the cumulative datum through order 3 has the order-≤3 gauge
as its kernel, equal cumulative data is exactly a difference in that
gauge, and the datum descends injectively to the cumulative quotient. -/
example {K : ContextField R A} :
    K ∈ gauge3 R A ↔ IsValuation K ∧ ∀ a b c, defect3 K a b c = 0 :=
  mem_gauge3_iff

example {K K' : ContextField R A} :
    Defect3Equiv K K' ↔ K - K' ∈ gauge3 R A :=
  defect3Equiv_iff_sub_mem_gauge3

example (K : ContextField R A) :
    Observable3.datum (Observable3.mk K) = (defect K, defect3 K) :=
  Observable3.datum_mk K

example : Function.Injective (Observable3.datum : Observable3 R A → _) :=
  Observable3.datum_injective

/-- README: on a distributive lattice the order-3 defect decomposes
exactly into pairwise defects at derived squares, so pairwise valuations
have none and it descends through the pairwise gauge to the observable
quotient. -/
example {D : Type*} [DistribLattice D] (K : ContextField D A) (a b c : D) :
    defect3 K a b c
      = defect K a b + defect K (a ⊔ b) c - defect K (a ⊓ c) (b ⊓ c) :=
  defect3_decompose K a b c

example {D : Type*} [DistribLattice D] {K : ContextField D A}
    (h : IsValuation K) (a b c : D) : defect3 K a b c = 0 :=
  defect3_eq_zero_of_isValuation h a b c

example {D : Type*} [DistribLattice D] {K K' : ContextField D A}
    (h : DefectEquiv K K') : defect3 K = defect3 K' :=
  defect3_eq_of_defectEquiv h

example {D : Type*} [DistribLattice D] (K : ContextField D A) :
    Observable.defect3 (Observable.mk K) = defect3 K :=
  Observable.defect3_mk K

/-- README: on distributive contexts the order-≤3 gauge collapses to the
pairwise gauge --- order 3 adds nothing. -/
example {D : Type*} [DistribLattice D] : gauge3 D A = gauge D A :=
  gauge3_eq_gauge

example {D : Type*} [DistribLattice D] {K K' : ContextField D A} :
    Defect3Equiv K K' ↔ DefectEquiv K K' :=
  defect3Equiv_iff_defectEquiv

/-- README: off distributivity descent fails --- on the diamond the height
field is a pairwise valuation with order-3 defect one at the atom triple,
which is nondegenerate: pairwise incomparable. -/
example : IsValuation Diamond.height :=
  Diamond.isValuation_height

example : defect3 Diamond.height Diamond.x Diamond.y Diamond.z = 1 :=
  Diamond.defect3_height

example :
    ¬Comparable Diamond.x Diamond.y ∧ ¬Comparable Diamond.x Diamond.z ∧
      ¬Comparable Diamond.y Diamond.z :=
  ⟨Diamond.not_comparable_x_y, Diamond.not_comparable_x_z,
    Diamond.not_comparable_y_z⟩

example :
    ∃ K K' : ContextField Diamond ℤ, DefectEquiv K K' ∧ defect3 K ≠ defect3 K' :=
  Diamond.exists_defectEquiv_defect3_ne

/-- README: on the diamond the gauges are strictly nested, and observation
through order 3 is strictly finer --- the height field and zero share the
pairwise observable and the cumulative observable separates them. -/
example : gauge3 Diamond ℤ < gauge Diamond ℤ :=
  Diamond.gauge3_lt_gauge

example : Observable.mk Diamond.height = Observable.mk (0 : ContextField Diamond ℤ) :=
  Diamond.observable_mk_height_eq

example : Observable3.mk Diamond.height ≠ Observable3.mk (0 : ContextField Diamond ℤ) :=
  Diamond.observable3_mk_height_ne

/-- README: the arithmetic lattice is provably distributive, so complete
pairwise data reconstructs the order-3 defect --- at the antichain
`2, 3, 5` through the derived square `(6, 5)`. -/
example : DistribLattice Arith :=
  inferInstance

example (K : ContextField Arith ℝ) :
    defect3 K (Arith.of 2) (Arith.of 3) (Arith.of 5)
      = defect K (Arith.of 2) (Arith.of 3) + defect K (Arith.of 6) (Arith.of 5) :=
  Arith.defect3_two_three_five K

/-- README: the sparse-face witness --- an explicit field with all three
of the triple's own face defects zero and order-3 defect one: the
triple's boundary never determines its order-3 defect. -/
example :
    ∃ K : ContextField Arith ℝ,
      defect K (Arith.of 2) (Arith.of 3) = 0 ∧
        defect K (Arith.of 2) (Arith.of 5) = 0 ∧
        defect K (Arith.of 3) (Arith.of 5) = 0 ∧
        defect3 K (Arith.of 2) (Arith.of 3) (Arith.of 5) ≠ 0 :=
  Arith.exists_defect_eq_zero_defect3_ne_zero

/-! ## Order 4

The claims below correspond to the order-4 paragraph of the "Order
separation" section of `README.md`.
-/

/-- README: degeneracy collapses the order-4 defect to an order-3 face. -/
example (K : ContextField R A) {a b : R} (h : a ≤ b) (c d : R) :
    defect4 K a b c d = defect3 K b c d :=
  defect4_of_le K h c d

/-- README: isolation --- the raw order-4 cube is alternating order-3 and
order-2 face data minus the order-4 defect, exactly, at the meet base. -/
example (K : ContextField R A) (a b c d : R) :
    mixedDiff [a, b, c, d] K (a ⊓ b ⊓ c ⊓ d)
      = defect3 K a b c + defect3 K a b d + defect3 K a c d + defect3 K b c d
        - (defect K a b + defect K a c + defect K a d + defect K b c
            + defect K b d + defect K c d)
        - defect4 K a b c d :=
  mixedDiff_quad_inf K a b c d

/-- README: the cumulative datum through order 4 --- gauge, equivalence,
injective quotient observation. -/
example {K : ContextField R A} :
    K ∈ gauge4 R A ↔ IsValuation K ∧ (∀ a b c, defect3 K a b c = 0) ∧
      ∀ a b c d, defect4 K a b c d = 0 :=
  mem_gauge4_iff

example {K K' : ContextField R A} :
    Defect4Equiv K K' ↔ K - K' ∈ gauge4 R A :=
  defect4Equiv_iff_sub_mem_gauge4

example (K : ContextField R A) :
    Observable4.datum (Observable4.mk K) = (defect K, defect3 K, defect4 K) :=
  Observable4.datum_mk K

example : Function.Injective (Observable4.datum : Observable4 R A → _) :=
  Observable4.datum_injective

/-- README: the exact recurrence on an arbitrary lattice --- the order-3
shape plus the field gap across the distributivity-defect interval. -/
example (K : ContextField R A) (a b c d : R) :
    defect4 K a b c d
      = defect3 K a b c + defect K (a ⊔ b ⊔ c) d
        - defect3 K (a ⊓ d) (b ⊓ d) (c ⊓ d)
        + (K ((a ⊔ b ⊔ c) ⊓ d) - K ((a ⊓ d) ⊔ (b ⊓ d) ⊔ (c ⊓ d))) :=
  defect4_recurrence K a b c d

/-- README: the search criterion --- on the order-≤3 gauge the order-4
defect is exactly the field gap across the distributivity-defect
interval. -/
example {K : ContextField R A} (hK : K ∈ gauge3 R A) (a b c d : R) :
    defect4 K a b c d
      = K ((a ⊔ b ⊔ c) ⊓ d) - K ((a ⊓ d) ⊔ (b ⊓ d) ⊔ (c ⊓ d)) :=
  defect4_eq_of_mem_gauge3 hK a b c d

/-- README: on distributive lattices the remainder vanishes, the order-4
defect decomposes through order 3 in the same shape as order 3 through
order 2, and the collapse persists. -/
example {D : Type*} [DistribLattice D] (K : ContextField D A) (a b c d : D) :
    defect4 K a b c d
      = defect3 K a b c + defect K (a ⊔ b ⊔ c) d
        - defect3 K (a ⊓ d) (b ⊓ d) (c ⊓ d) :=
  defect4_decompose K a b c d

example {D : Type*} [DistribLattice D] {K : ContextField D A}
    (h : IsValuation K) (a b c d : D) : defect4 K a b c d = 0 :=
  defect4_eq_zero_of_isValuation h a b c d

example {D : Type*} [DistribLattice D] : gauge4 D A = gauge D A :=
  gauge4_eq_gauge

example {D : Type*} [DistribLattice D] {K K' : ContextField D A} :
    Defect4Equiv K K' ↔ DefectEquiv K K' :=
  defect4Equiv_iff_defectEquiv

/-- README: the order-3 recurrence on an arbitrary lattice, and its
criterion --- on the pairwise gauge the order-3 defect is exactly the
two-variable distributivity gap. -/
example (K : ContextField R A) (a b c : R) :
    defect3 K a b c
      = defect K a b + defect K (a ⊔ b) c - defect K (a ⊓ c) (b ⊓ c)
        + (K ((a ⊔ b) ⊓ c) - K ((a ⊓ c) ⊔ (b ⊓ c))) :=
  defect3_recurrence K a b c

example {K : ContextField R A} (hK : K ∈ gauge R A) (a b c : R) :
    defect3 K a b c = K ((a ⊔ b) ⊓ c) - K ((a ⊓ c) ⊔ (b ⊓ c)) :=
  defect3_eq_of_mem_gauge hK a b c

/-- README: saturation --- order-≤3 gauge fields are blind to every
two-variable distributivity interval, the blindness propagates, and the
order-4 defect vanishes on the order-≤3 gauge, on every lattice. -/
example {K : ContextField R A} (hK : K ∈ gauge3 R A) (a b c : R) :
    K ((a ⊔ b) ⊓ c) = K ((a ⊓ c) ⊔ (b ⊓ c)) :=
  apply_eq_of_mem_gauge3 hK a b c

example {K : ContextField R A} (hK : K ∈ gauge3 R A) (a b c d : R) :
    defect4 K a b c d = 0 :=
  defect4_eq_zero_of_mem_gauge3 hK a b c d

/-- README: the saturation theorem --- the order-≤4 gauge is the order-≤3
gauge on every lattice and target: cumulative observation cannot become
strictly finer at order 4. -/
example : gauge4 R A = gauge3 R A :=
  gauge4_eq_gauge3

example {K K' : ContextField R A} : Defect4Equiv K K' ↔ Defect3Equiv K K' :=
  defect4Equiv_iff_defect3Equiv

example {K K' : ContextField R A} (h : Defect3Equiv K K') :
    defect4 K = defect4 K' :=
  defect4_eq_of_defect3Equiv h

/-- README: chains kill order 4 identically. -/
example {C : Type*} [LinearOrder C] (K : ContextField C A) (a b c d : C) :
    defect4 K a b c d = 0 :=
  defect4_eq_zero_of_linearOrder K a b c d

/-- README: the recurrence instantiated at the arithmetic antichain
`2, 3, 5, 7`. -/
example (K : ContextField Arith ℝ) :
    defect4 K (Arith.of 2) (Arith.of 3) (Arith.of 5) (Arith.of 7)
      = defect3 K (Arith.of 2) (Arith.of 3) (Arith.of 5)
        + defect K (Arith.of 30) (Arith.of 7) :=
  Arith.defect4_two_three_five_seven K

/-! ## The full hierarchy

The claims below correspond to the closing paragraph of the "Order
separation" section of `README.md`.
-/

/-- README: one defect for every finite family, whose low arities recover
the committed definitions. -/
example (K : ContextField R A) (a d : R) : defectFam K d [a] = defect K a d :=
  defectFam_pair K a d

example (K : ContextField R A) (a b c : R) :
    defectFam K c [b, a] = defect3 K a b c :=
  defectFam_triple K a b c

example (K : ContextField R A) (a b c d : R) :
    defectFam K d [c, b, a] = defect4 K a b c d :=
  defectFam_quad K a b c d

/-- README: the exact recurrence of the hierarchy, with the finite
distributivity-gap remainder, on an arbitrary lattice. -/
example (K : ContextField R A) (d a : R) (l : List R) :
    defectFam K d (a :: l)
      = defectFam K a l + defect K (supFam a l) d
        - defectFam K (a ⊓ d) (l.map (· ⊓ d))
        + (K (supFam a l ⊓ d) - K (supFam (a ⊓ d) (l.map (· ⊓ d)))) :=
  defectFam_cons K d a l

/-- README: binary blindness extends to finite joins. -/
example {K : ContextField R A} (hK : K ∈ gauge3 R A) (l : List R) (a c : R) :
    K (supFam a l ⊓ c) = K (supFam (a ⊓ c) (l.map (· ⊓ c))) :=
  supFam_inf_apply_eq_of_mem_gauge3 hK l a c

/-- README: every field in the order-≤3 gauge has vanishing defect at
every arity. -/
example {K : ContextField R A} (hK : K ∈ gauge3 R A) (l : List R) (a : R) :
    defectFam K a l = 0 :=
  defectFam_eq_zero_of_mem_gauge3 hK l a

/-- README: one defect for one family --- any two list presentations of
the same finite family have the same defect. -/
example (K : ContextField R A) {a b : R} {l l' : List R}
    (h : (a :: l).Perm (b :: l')) : defectFam K a l = defectFam K b l' :=
  defectFam_perm K h

/-- README: degeneration --- a comparable pair anywhere collapses the
family defect one order, with repeated entries as the diagonal. -/
example (K : ContextField R A) {a b : R} (h : a ≤ b) (l : List R) :
    defectFam K a (b :: l) = defectFam K b l :=
  defectFam_of_le K h l

example (K : ContextField R A) (a : R) (l : List R) :
    defectFam K a (a :: l) = defectFam K a l :=
  defectFam_cons_self K a l

example (K : ContextField R A) {a b c : R} {m l : List R} (h : a ≤ b)
    (hp : (c :: m).Perm (a :: b :: l)) :
    defectFam K c m = defectFam K b l :=
  defectFam_of_perm_of_le K h hp

/-- README: a family dominated by its head has no defect. -/
example {K : ContextField R A} {a : R} {l : List R} (h : ∀ x ∈ l, x ≤ a) :
    defectFam K a l = 0 :=
  defectFam_of_forall_le h

/-- README: the family defect is natural in the context system. -/
example {R' : Type*} [Lattice R'] (f : LatticeHom R R') (K : ContextField R' A)
    (a : R) (l : List R) :
    defectFam (K ∘ f) a l = defectFam K (f a) (l.map f) :=
  defectFam_comp f K a l

/-- README: order 3 is the final refinement --- the gauge of the whole
hierarchy is the order-≤3 gauge, on every lattice and target. -/
example {K : ContextField R A} :
    K ∈ gaugeFam R A ↔ ∀ (a : R) (l : List R), defectFam K a l = 0 :=
  mem_gaugeFam_iff

example : gaugeFam R A = gauge3 R A :=
  gaugeFam_eq_gauge3

/-! ## The final observable on the diamond (classification)

The claims below correspond to the closing paragraph of the "Order
separation" section of `README.md`.
-/

/-- README: the order-≤3 gauge of the diamond is exactly the constant
fields, for every additive commutative group. -/
example {K : ContextField Diamond A} :
    K ∈ gauge3 Diamond A ↔ ∃ c : A, K = ContextField.const Diamond c :=
  Diamond.mem_gauge3_iff_exists_const

/-- README: two diamond fields share the final observable exactly when
they differ by a constant. -/
example {K K' : ContextField Diamond A} :
    Observable3.mk K = Observable3.mk K'
      ↔ ∃ c : A, K - K' = ContextField.const Diamond c :=
  Diamond.observable3_mk_eq_mk_iff

/-- README: the observable class and the value at any one context
determine the field. -/
example {K K' : ContextField Diamond A} (p : Diamond)
    (h : Observable3.mk K = Observable3.mk K') (hp : K p = K' p) : K = K' :=
  Diamond.eq_of_mk_eq_of_apply_eq p h hp

/-- README: every class contains exactly one field normalized to zero at
a chosen context. -/
example (p : Diamond) (K : ContextField Diamond A) :
    ∃! K₀ : ContextField Diamond A,
      Observable3.mk K₀ = Observable3.mk K ∧ K₀ p = 0 :=
  Diamond.existsUnique_mk_eq_and_apply_eq_zero p K

/-! ## Sparse reconstruction on the diamond (the canonical datum)

The claims below correspond to the sparse-reconstruction paragraph of
the "Order separation" section of `README.md`.
-/

/-- README: four coordinates are complete --- equality of the canonical
datum is equality in the final observable. -/
example {K K' : ContextField Diamond A} :
    Diamond.canonicalDatum K = Diamond.canonicalDatum K'
      ↔ Observable3.mk K = Observable3.mk K' :=
  Diamond.canonicalDatum_eq_iff

/-- README: hence the datum determines every finite-family defect. -/
example {K K' : ContextField Diamond A}
    (h : Diamond.canonicalDatum K = Diamond.canonicalDatum K')
    (a : Diamond) (l : List Diamond) : defectFam K a l = defectFam K' a l :=
  Diamond.defectFam_eq_of_canonicalDatum_eq h a l

/-- README: the normalized inverse realizes every quadruple. -/
example (p q r s : A) :
    Diamond.canonicalDatum (Diamond.reconstruct p q r s) = (p, q, r, s) :=
  Diamond.canonicalDatum_reconstruct p q r s

example (p q r s : A) : Diamond.reconstruct p q r s Diamond.bot = 0 :=
  rfl

/-- README: adjoining the bottom value reconstructs the entire field. -/
example (K : ContextField Diamond A) :
    Diamond.reconstruct (defect K Diamond.x Diamond.y)
        (defect K Diamond.x Diamond.z) (defect K Diamond.y Diamond.z)
        (defect3 K Diamond.x Diamond.y Diamond.z)
      + ContextField.const Diamond (K Diamond.bot) = K :=
  Diamond.reconstruct_canonicalDatum_add_const K

/-- README: the inverse lands in the class it reconstructs. -/
example (K : ContextField Diamond A) :
    Observable3.mk (Diamond.reconstruct (defect K Diamond.x Diamond.y)
        (defect K Diamond.x Diamond.z) (defect K Diamond.y Diamond.z)
        (defect3 K Diamond.x Diamond.y Diamond.z))
      = Observable3.mk K :=
  Diamond.observable3_mk_reconstruct K

/-- README: irredundancy --- deleting any one coordinate destroys
completeness, with explicit witnesses over every nontrivial target. -/
example [Nontrivial A] :
    ∃ K K' : ContextField Diamond A,
      defect K Diamond.x Diamond.y = defect K' Diamond.x Diamond.y ∧
        defect K Diamond.x Diamond.z = defect K' Diamond.x Diamond.z ∧
        defect K Diamond.y Diamond.z = defect K' Diamond.y Diamond.z ∧
        Observable3.mk K ≠ Observable3.mk K' :=
  Diamond.exists_pqr_eq_mk_ne

example [Nontrivial A] :
    ∃ K K' : ContextField Diamond A,
      defect K Diamond.x Diamond.z = defect K' Diamond.x Diamond.z ∧
        defect K Diamond.y Diamond.z = defect K' Diamond.y Diamond.z ∧
        defect3 K Diamond.x Diamond.y Diamond.z
          = defect3 K' Diamond.x Diamond.y Diamond.z ∧
        Observable3.mk K ≠ Observable3.mk K' :=
  Diamond.exists_qrs_eq_mk_ne

example [Nontrivial A] :
    ∃ K K' : ContextField Diamond A,
      defect K Diamond.x Diamond.y = defect K' Diamond.x Diamond.y ∧
        defect K Diamond.y Diamond.z = defect K' Diamond.y Diamond.z ∧
        defect3 K Diamond.x Diamond.y Diamond.z
          = defect3 K' Diamond.x Diamond.y Diamond.z ∧
        Observable3.mk K ≠ Observable3.mk K' :=
  Diamond.exists_prs_eq_mk_ne

example [Nontrivial A] :
    ∃ K K' : ContextField Diamond A,
      defect K Diamond.x Diamond.y = defect K' Diamond.x Diamond.y ∧
        defect K Diamond.x Diamond.z = defect K' Diamond.x Diamond.z ∧
        defect3 K Diamond.x Diamond.y Diamond.z
          = defect3 K' Diamond.x Diamond.y Diamond.z ∧
        Observable3.mk K ≠ Observable3.mk K' :=
  Diamond.exists_pqs_eq_mk_ne

/-! ## The finite Gibbs boundary on the diamond

The claims below correspond to the distributivity-obstruction paragraph
of the "Order separation" section of `README.md`.
-/

/-- README: the state map of any realization is a lattice homomorphism
into the distributive lattice of finite sets. -/
example (X : FiniteGibbs R Ω) (r : R) : X.statesHom r = X.states r :=
  X.statesHom_apply r

/-- README: every lattice homomorphism from the diamond into a
distributive lattice is constant. -/
example {D : Type*} [DistribLattice D] (f : LatticeHom Diamond D)
    (a : Diamond) : f a = f Diamond.bot :=
  Diamond.latticeHom_const f a

/-- README: so every realization on the diamond has constant state
spaces, partition function, and log-partition. -/
example {Ω' : Type*} [DecidableEq Ω'] (X : FiniteGibbs Diamond Ω')
    (a : Diamond) : X.states a = X.states Diamond.bot :=
  Diamond.states_eq_states_bot X a

example {Ω' : Type*} [DecidableEq Ω'] (X : FiniteGibbs Diamond Ω')
    (a : Diamond) : X.partition a = X.partition Diamond.bot :=
  Diamond.partition_eq_partition_bot X a

example {Ω' : Type*} [DecidableEq Ω'] (X : FiniteGibbs Diamond Ω')
    (a : Diamond) : X.logPartition a = X.logPartition Diamond.bot :=
  Diamond.logPartition_eq_logPartition_bot X a

/-- README: the exact field classification --- realizable iff constant. -/
example {K : ContextField Diamond ℝ} :
    Realizable K ↔ ∃ c : ℝ, K = ContextField.const Diamond c :=
  Diamond.realizable_iff_exists_const

/-- README: the class attains exactly the zero canonical datum. -/
example {p q r s : ℝ} :
    Diamond.CanonicalDatumRealizable p q r s
      ↔ ((p, q, r, s) : ℝ × ℝ × ℝ × ℝ) = (0, 0, 0, 0) :=
  Diamond.canonicalDatumRealizable_iff

/-- README: the witness satisfies every previously known necessary
condition --- nonconstant, monotone, exponentially a valuation,
nonnegative pairwise defects, nonzero canonical datum --- and is
realizable by nothing. -/
example : Diamond.logCountField Diamond.bot ≠ Diamond.logCountField Diamond.x :=
  Diamond.logCountField_bot_ne

example : Monotone Diamond.logCountField :=
  Diamond.monotone_logCountField

/-- README: the exact witness values `Z = (1, 2, 2, 2, 3)`. -/
example :
    Diamond.countField Diamond.bot = 1 ∧ Diamond.countField Diamond.x = 2 ∧
      Diamond.countField Diamond.y = 2 ∧ Diamond.countField Diamond.z = 2 ∧
      Diamond.countField Diamond.top = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- README: the exact bridge `exp ∘ K = Z`. -/
example : Real.exp ∘ Diamond.logCountField = Diamond.countField :=
  Diamond.exp_comp_logCountField

example : IsValuation (Real.exp ∘ Diamond.logCountField) :=
  Diamond.isValuation_exp_logCountField

example (a b : Diamond) : 0 ≤ defect Diamond.logCountField a b :=
  Diamond.defect_logCountField_nonneg a b

example : Diamond.canonicalDatum Diamond.logCountField ≠ ((0 : ℝ), 0, 0, 0) :=
  Diamond.canonicalDatum_logCountField_ne

example : ¬Realizable Diamond.logCountField :=
  Diamond.not_realizable_logCountField

/-! ## The algebraic envelope

The claims below correspond to the envelope paragraph of the "Order
separation" section of `README.md`.
-/

/-- README: every finite Gibbs partition function is a positive monotone
valuation, and the log-partition is its logarithmic field. -/
example (X : FiniteGibbs R Ω) : IsPositiveValuation X.partition :=
  X.isPositiveValuation_partition

example (X : FiniteGibbs R Ω) : X.logPartition = logField X.partition :=
  X.logPartition_eq_logField

/-- README: the finite Gibbs laws factor through the envelope ---
recognition identity, exact correction, nonnegative defect, sharp zero
law, from positivity, monotonicity, and the valuation law alone. -/
example {Z : ContextField R ℝ} (hZ : IsPositiveValuation Z) (a b : R) :
    defect (logField Z) a b
      = Real.log (Z a * Z b / (Z (a ⊓ b) * Z (a ⊔ b))) :=
  hZ.defect_logField a b

example {Z : ContextField R ℝ} (hZ : IsPositiveValuation Z) (a b : R) :
    Z a * Z b
      = Z (a ⊓ b) * Z (a ⊔ b) + (Z a - Z (a ⊓ b)) * (Z b - Z (a ⊓ b)) :=
  hZ.mul_eq a b

example {Z : ContextField R ℝ} (hZ : IsPositiveValuation Z) (a b : R) :
    0 ≤ defect (logField Z) a b :=
  hZ.defect_logField_nonneg a b

example {Z : ContextField R ℝ} (hZ : IsPositiveValuation Z) {a b : R} :
    defect (logField Z) a b = 0 ↔ Z (a ⊓ b) = Z a ∨ Z (a ⊓ b) = Z b :=
  hZ.defect_logField_eq_zero_iff

/-- README: the converse boundary --- over a decidable carrier every
positive valuation is the total mass of the trivial singleton
presentation: state-set geometry alone adds no restriction. -/
example {R' : Type*} [Lattice R'] [DecidableEq R'] {Z : ContextField R' ℝ}
    (hZ : IsPositiveValuation Z) :
    ∃ (states : R' → Finset R') (weight : R' → ℝ),
      (∀ r, (states r).Nonempty) ∧ (∀ o, 0 < weight o) ∧
        ∀ r, (∑ o ∈ states r, weight o) = Z r :=
  hZ.exists_singleton_presentation

/-- README: the witness values lie in the envelope --- and outside the
finite Gibbs class, because no distributive state representation
exists. -/
example : IsPositiveValuation Diamond.countField :=
  Diamond.isPositiveValuation_countField

example : Diamond.logCountField = logField Diamond.countField :=
  Diamond.logCountField_eq_logField

/-! ## The diamond code system

The claims below correspond to the restriction paragraph of the "Order
separation" section of `README.md`.
-/

/-- README: every top-to-atom restriction of the code system is
surjective. -/
example :
    Function.Surjective
      (Diamond.codeSystem.restrict (show Diamond.x ≤ Diamond.top from by decide)) :=
  Diamond.surjective_restrict_x

example :
    Function.Surjective
      (Diamond.codeSystem.restrict (show Diamond.y ≤ Diamond.top from by decide)) :=
  Diamond.surjective_restrict_y

example :
    Function.Surjective
      (Diamond.codeSystem.restrict (show Diamond.z ≤ Diamond.top from by decide)) :=
  Diamond.surjective_restrict_z

/-- README: each atom-pair comparison injects the three global states
into the four compatible pairs and misses exactly one. -/
example : Fintype.card Diamond.Code = 3 :=
  Diamond.card_code

example : Function.Injective (Diamond.codeSystem.compare Diamond.x Diamond.y) :=
  Diamond.compare_xy_injective

example : Fintype.card (Diamond.codeSystem.Compat Diamond.x Diamond.y) = 4 :=
  Diamond.card_compat_xy

example :
    Fintype.card
      {p : Diamond.codeSystem.Compat Diamond.x Diamond.y //
        ∀ s, Diamond.codeSystem.compare Diamond.x Diamond.y s ≠ p} = 1 :=
  Diamond.card_missed_xy

/-- README: the triple comparison injects them into the eight compatible
triples and misses exactly five. -/
example :
    Function.Injective
      (Diamond.codeSystem.compare3 Diamond.x Diamond.y Diamond.z) :=
  Diamond.compare3_injective

example :
    Fintype.card (Diamond.codeSystem.Compat3 Diamond.x Diamond.y Diamond.z) = 8 :=
  Diamond.card_compat3

example :
    Fintype.card
      {t : Diamond.codeSystem.Compat3 Diamond.x Diamond.y Diamond.z //
        ∀ s, Diamond.codeSystem.compare3 Diamond.x Diamond.y Diamond.z s ≠ t}
      = 5 :=
  Diamond.card_missed3

/-- README: the bridge --- the canonical datum of the code system's
field is exactly the logarithmic cardinal ratios of the comparison
objects to the global states. -/
example :
    Diamond.canonicalDatum Diamond.codeSystem.logCard
      = (Real.log ((Fintype.card (Diamond.codeSystem.Compat Diamond.x Diamond.y) : ℝ)
            / (Fintype.card (Diamond.codeSystem.states Diamond.top) : ℝ)),
          Real.log ((Fintype.card (Diamond.codeSystem.Compat Diamond.x Diamond.z) : ℝ)
            / (Fintype.card (Diamond.codeSystem.states Diamond.top) : ℝ)),
          Real.log ((Fintype.card (Diamond.codeSystem.Compat Diamond.y Diamond.z) : ℝ)
            / (Fintype.card (Diamond.codeSystem.states Diamond.top) : ℝ)),
          Real.log ((Fintype.card
              (Diamond.codeSystem.Compat3 Diamond.x Diamond.y Diamond.z) : ℝ)
            / (Fintype.card (Diamond.codeSystem.states Diamond.top) : ℝ))) :=
  Diamond.canonicalDatum_logCard

/-- README: the logarithmic cardinality field is exactly the witness
field, and its canonical datum is exact. -/
example : Diamond.codeSystem.logCard = Diamond.logCountField :=
  Diamond.logCard_codeSystem

example :
    Diamond.canonicalDatum Diamond.logCountField
      = (Real.log (4 / 3), Real.log (4 / 3), Real.log (4 / 3),
          Real.log (8 / 3)) :=
  Diamond.canonicalDatum_logCountField_eq

/-! ## The pairwise recognition theorem

The claims below correspond to the recognition paragraph of the "Order
separation" section of `README.md`.
-/

/-- README: the `logCard` defect of every finite restriction system
decomposes exactly into the comparison-cardinality term and the
fiber-balance residue. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b : R) :
    defect F.logCard a b = F.comparisonTerm a b + F.residue a b :=
  F.defect_logCard a b

/-- README: under an injective comparison the comparison term counts
the missed compatible states against the global states. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) {a b : R}
    (h : Function.Injective (F.compare a b)) :
    F.comparisonTerm a b
      = Real.log (1 + (Fintype.card (F.Missed a b) : ℝ)
          / (Fintype.card (F.states (a ⊔ b)) : ℝ)) :=
  F.comparisonTerm_eq_of_injective h

/-- README: …hence is nonnegative… -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) {a b : R}
    (h : Function.Injective (F.compare a b)) :
    0 ≤ F.comparisonTerm a b :=
  F.comparisonTerm_nonneg h

/-- README: …and zero exactly when the comparison is surjective. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) {a b : R}
    (h : Function.Injective (F.compare a b)) :
    F.comparisonTerm a b = 0 ↔ Function.Surjective (F.compare a b) :=
  F.comparisonTerm_eq_zero_iff h

/-- README: the residue vanishes exactly under the cardinal balance. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b : R) :
    F.residue a b = 0
      ↔ Fintype.card (F.Compat a b) * Fintype.card (F.states (a ⊓ b))
          = Fintype.card (F.states a) * Fintype.card (F.states b) :=
  F.residue_eq_zero_iff a b

/-- README: constant fiber cardinality of either restriction leg to the
meet forces the balance. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b : R) (n : ℕ)
    (h : ∀ t : F.states (a ⊓ b),
      Fintype.card { s : F.states a // F.restrict inf_le_left s = t } = n) :
    Fintype.card (F.Compat a b) * Fintype.card (F.states (a ⊓ b))
      = Fintype.card (F.states a) * Fintype.card (F.states b) :=
  F.balance_of_const_fiber_left a b n h

example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b : R) (n : ℕ)
    (h : ∀ t : F.states (a ⊓ b),
      Fintype.card { u : F.states b // F.restrict inf_le_right u = t } = n) :
    Fintype.card (F.Compat a b) * Fintype.card (F.states (a ⊓ b))
      = Fintype.card (F.states a) * Fintype.card (F.states b) :=
  F.balance_of_const_fiber_right a b n h

/-- README: on the diamond code system every atom pair is balanced. -/
example :
    Fintype.card (Diamond.codeSystem.Compat Diamond.x Diamond.y)
        * Fintype.card (Diamond.codeSystem.states (Diamond.x ⊓ Diamond.y))
      = Fintype.card (Diamond.codeSystem.states Diamond.x)
        * Fintype.card (Diamond.codeSystem.states Diamond.y) :=
  Diamond.balance_xy

/-- README: …so the pair coordinates follow by instantiation. -/
example :
    defect Diamond.codeSystem.logCard Diamond.x Diamond.y = Real.log (4 / 3) :=
  Diamond.defect_logCard_xy

example :
    defect Diamond.codeSystem.logCard Diamond.x Diamond.z = Real.log (4 / 3) :=
  Diamond.defect_logCard_xz

example :
    defect Diamond.codeSystem.logCard Diamond.y Diamond.z = Real.log (4 / 3) :=
  Diamond.defect_logCard_yz

/-! ## The order-3 recognition theorem

The claims below correspond to the order-3 recognition paragraph of the
"Order separation" section of `README.md`.
-/

/-- README: the order-3 `logCard` defect of every finite restriction
system decomposes exactly into the triple comparison-cardinality term
and the triple fiber-balance residue. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b c : R) :
    defect3 F.logCard a b c = F.comparisonTerm3 a b c + F.residue3 a b c :=
  F.defect3_logCard a b c

/-- README: under an injective triple comparison the triple comparison
term counts the missed compatible triples against the global states. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) {a b c : R}
    (h : Function.Injective (F.compare3 a b c)) :
    F.comparisonTerm3 a b c
      = Real.log (1 + (Fintype.card (F.Missed3 a b c) : ℝ)
          / (Fintype.card (F.states (a ⊔ b ⊔ c)) : ℝ)) :=
  F.comparisonTerm3_eq_of_injective h

/-- README: …hence is nonnegative… -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) {a b c : R}
    (h : Function.Injective (F.compare3 a b c)) :
    0 ≤ F.comparisonTerm3 a b c :=
  F.comparisonTerm3_nonneg h

/-- README: …and zero exactly when the triple comparison is
surjective. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) {a b c : R}
    (h : Function.Injective (F.compare3 a b c)) :
    F.comparisonTerm3 a b c = 0 ↔ Function.Surjective (F.compare3 a b c) :=
  F.comparisonTerm3_eq_zero_iff h

/-- README: the triple residue vanishes exactly under the triple
cardinal balance. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b c : R) :
    F.residue3 a b c = 0
      ↔ Fintype.card (F.Compat3 a b c) * Fintype.card (F.states (a ⊓ b))
            * Fintype.card (F.states (a ⊓ c)) * Fintype.card (F.states (b ⊓ c))
          = Fintype.card (F.states a) * Fintype.card (F.states b)
            * Fintype.card (F.states c)
            * Fintype.card (F.states (a ⊓ b ⊓ c)) :=
  F.residue3_eq_zero_iff a b c

/-- README: when the three pairwise meets coincide, constant fiber
cardinality of any two of the three restriction legs to the common meet
forces the triple balance. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) {a b c m : R}
    (hab : a ⊓ b = m) (hac : a ⊓ c = m) (hbc : b ⊓ c = m)
    (hma : m ≤ a) (hmb : m ≤ b) (n k : ℕ)
    (hn : ∀ t : F.states m,
      Fintype.card { s : F.states a // F.restrict hma s = t } = n)
    (hk : ∀ t : F.states m,
      Fintype.card { u : F.states b // F.restrict hmb u = t } = k) :
    Fintype.card (F.Compat3 a b c) * Fintype.card (F.states (a ⊓ b))
        * Fintype.card (F.states (a ⊓ c)) * Fintype.card (F.states (b ⊓ c))
      = Fintype.card (F.states a) * Fintype.card (F.states b)
        * Fintype.card (F.states c) * Fintype.card (F.states (a ⊓ b ⊓ c)) :=
  F.balance3_of_const_fiber_left_middle hab hac hbc hma hmb n k hn hk

example {R : Type*} [Lattice R] (F : FiniteRestriction R) {a b c m : R}
    (hab : a ⊓ b = m) (hac : a ⊓ c = m) (hbc : b ⊓ c = m)
    (hma : m ≤ a) (hmc : m ≤ c) (n k : ℕ)
    (hn : ∀ t : F.states m,
      Fintype.card { s : F.states a // F.restrict hma s = t } = n)
    (hk : ∀ t : F.states m,
      Fintype.card { v : F.states c // F.restrict hmc v = t } = k) :
    Fintype.card (F.Compat3 a b c) * Fintype.card (F.states (a ⊓ b))
        * Fintype.card (F.states (a ⊓ c)) * Fintype.card (F.states (b ⊓ c))
      = Fintype.card (F.states a) * Fintype.card (F.states b)
        * Fintype.card (F.states c) * Fintype.card (F.states (a ⊓ b ⊓ c)) :=
  F.balance3_of_const_fiber_left_right hab hac hbc hma hmc n k hn hk

example {R : Type*} [Lattice R] (F : FiniteRestriction R) {a b c m : R}
    (hab : a ⊓ b = m) (hac : a ⊓ c = m) (hbc : b ⊓ c = m)
    (hmb : m ≤ b) (hmc : m ≤ c) (n k : ℕ)
    (hn : ∀ t : F.states m,
      Fintype.card { u : F.states b // F.restrict hmb u = t } = n)
    (hk : ∀ t : F.states m,
      Fintype.card { v : F.states c // F.restrict hmc v = t } = k) :
    Fintype.card (F.Compat3 a b c) * Fintype.card (F.states (a ⊓ b))
        * Fintype.card (F.states (a ⊓ c)) * Fintype.card (F.states (b ⊓ c))
      = Fintype.card (F.states a) * Fintype.card (F.states b)
        * Fintype.card (F.states c) * Fintype.card (F.states (a ⊓ b ⊓ c)) :=
  F.balance3_of_const_fiber_middle_right hab hac hbc hmb hmc n k hn hk

/-- README: on the diamond code system the triple balance holds
structurally. -/
example :
    Fintype.card (Diamond.codeSystem.Compat3 Diamond.x Diamond.y Diamond.z)
        * Fintype.card (Diamond.codeSystem.states (Diamond.x ⊓ Diamond.y))
        * Fintype.card (Diamond.codeSystem.states (Diamond.x ⊓ Diamond.z))
        * Fintype.card (Diamond.codeSystem.states (Diamond.y ⊓ Diamond.z))
      = Fintype.card (Diamond.codeSystem.states Diamond.x)
        * Fintype.card (Diamond.codeSystem.states Diamond.y)
        * Fintype.card (Diamond.codeSystem.states Diamond.z)
        * Fintype.card
            (Diamond.codeSystem.states (Diamond.x ⊓ Diamond.y ⊓ Diamond.z)) :=
  Diamond.balance3_xyz

/-- README: …so the order-3 coordinate follows by instantiation,
`log (1 + 5/3) = log (8/3)`. -/
example :
    defect3 Diamond.codeSystem.logCard Diamond.x Diamond.y Diamond.z
      = Real.log (8 / 3) :=
  Diamond.defect3_logCard_xyz

/-! ## Observational equivalence and incidence blindness

The claims below correspond to the incidence paragraphs of the "Order
separation" section of `README.md`.
-/

/-- README: a finite map partitions its codomain into reached and
missed values… -/
example {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (f : A → B) :
    Fintype.card B
      = Fintype.card (Incidence.Reached f) + Fintype.card (Incidence.Missed f) :=
  Incidence.card_eq_reached_add_missed f

/-- README: …and its domain into the reached codomain and the
redundancy. -/
example {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (f : A → B) :
    Fintype.card A
      = Fintype.card (Incidence.Reached f) + Incidence.redundancy f :=
  Incidence.card_eq_reached_add_redundancy f

/-- README: injectivity is exactly zero redundancy… -/
example {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (f : A → B) :
    Function.Injective f ↔ Incidence.redundancy f = 0 :=
  Incidence.injective_iff_redundancy_eq_zero f

/-- README: …and surjectivity exactly zero missed cardinality. -/
example {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (f : A → B) :
    Function.Surjective f ↔ Fintype.card (Incidence.Missed f) = 0 :=
  Incidence.surjective_iff_card_missed_eq_zero f

/-- README: the comparison term is the logarithmic ratio of
reached-plus-missed to reached-plus-redundancy. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b : R) :
    F.comparisonTerm a b
      = Real.log
          (((Fintype.card (Incidence.Reached (F.compare a b))
                + Fintype.card (Incidence.Missed (F.compare a b)) : ℕ) : ℝ)
            / ((Fintype.card (Incidence.Reached (F.compare a b))
                + Incidence.redundancy (F.compare a b) : ℕ) : ℝ)) :=
  F.comparisonTerm_eq_incidence a b

example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b c : R) :
    F.comparisonTerm3 a b c
      = Real.log
          (((Fintype.card (Incidence.Reached (F.compare3 a b c))
                + Fintype.card (Incidence.Missed (F.compare3 a b c)) : ℕ) : ℝ)
            / ((Fintype.card (Incidence.Reached (F.compare3 a b c))
                + Incidence.redundancy (F.compare3 a b c) : ℕ) : ℝ)) :=
  F.comparisonTerm3_eq_incidence a b c

/-- README: the complete chamber law --- positive exactly when missed
states outnumber redundancy… -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b : R) :
    0 < F.comparisonTerm a b
      ↔ Incidence.redundancy (F.compare a b)
          < Fintype.card (Incidence.Missed (F.compare a b)) :=
  F.comparisonTerm_pos_iff a b

/-- README: …zero exactly when they are equal --- balanced
undercoverage and overidentification, not successful gluing… -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b : R) :
    F.comparisonTerm a b = 0
      ↔ Fintype.card (Incidence.Missed (F.compare a b))
          = Incidence.redundancy (F.compare a b) :=
  F.comparisonTerm_eq_zero_iff_missed_eq_redundancy a b

/-- README: …negative exactly when redundancy outnumbers missed
states. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b : R) :
    F.comparisonTerm a b < 0
      ↔ Fintype.card (Incidence.Missed (F.compare a b))
          < Incidence.redundancy (F.compare a b) :=
  F.comparisonTerm_neg_iff a b

/-- README: the same chambers hold at order 3. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b c : R) :
    0 < F.comparisonTerm3 a b c
      ↔ Incidence.redundancy (F.compare3 a b c)
          < Fintype.card (Incidence.Missed (F.compare3 a b c)) :=
  F.comparisonTerm3_pos_iff a b c

example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b c : R) :
    F.comparisonTerm3 a b c = 0
      ↔ Fintype.card (Incidence.Missed (F.compare3 a b c))
          = Incidence.redundancy (F.compare3 a b c) :=
  F.comparisonTerm3_eq_zero_iff_missed_eq_redundancy a b c

example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b c : R) :
    F.comparisonTerm3 a b c < 0
      ↔ Fintype.card (Incidence.Missed (F.compare3 a b c))
          < Incidence.redundancy (F.compare3 a b c) :=
  F.comparisonTerm3_neg_iff a b c

/-- README: on the diamond, observational equivalence is exactly the
proportional state-cardinality profile --- no restriction map in the
criterion. -/
example (F G : FiniteRestriction Diamond) :
    ObservationalEquiv F G
      ↔ ∀ r : Diamond,
          Fintype.card (F.states r) * Fintype.card (G.states Diamond.bot)
            = Fintype.card (G.states r) * Fintype.card (F.states Diamond.bot) :=
  Diamond.observationalEquiv_iff F G

/-- README: the second code system keeps every top-to-atom restriction
surjective… -/
example :
    Function.Surjective
      (Diamond.codeSystem2.restrict (show Diamond.x ≤ Diamond.top from by decide)) :=
  Diamond.surjective_restrict2_x

example :
    Function.Surjective
      (Diamond.codeSystem2.restrict (show Diamond.y ≤ Diamond.top from by decide)) :=
  Diamond.surjective_restrict2_y

example :
    Function.Surjective
      (Diamond.codeSystem2.restrict (show Diamond.z ≤ Diamond.top from by decide)) :=
  Diamond.surjective_restrict2_z

/-- README: …carries the same cardinality field… -/
example : Diamond.codeSystem2.logCard = Diamond.codeSystem.logCard :=
  Diamond.logCard_codeSystem2

/-- README: …agrees on all pairwise, order-3, and higher finite-family
defect data… -/
example (a b : Diamond) :
    defect Diamond.codeSystem2.logCard a b
      = defect Diamond.codeSystem.logCard a b :=
  Diamond.defect_logCard_codeSystem2 a b

example (a b c : Diamond) :
    defect3 Diamond.codeSystem2.logCard a b c
      = defect3 Diamond.codeSystem.logCard a b c :=
  Diamond.defect3_logCard_codeSystem2 a b c

example (a : Diamond) (l : List Diamond) :
    defectFam Diamond.codeSystem2.logCard a l
      = defectFam Diamond.codeSystem.logCard a l :=
  Diamond.defectFam_logCard_codeSystem2 a l

/-- README: …and is observationally equivalent to the first. -/
example : ObservationalEquiv Diamond.codeSystem2 Diamond.codeSystem :=
  Diamond.observationalEquiv_codeSystem2

/-- README: yet its `(x, y)` comparison reaches two pairs, misses two,
with redundancy one… -/
example :
    Fintype.card (Incidence.Reached (Diamond.codeSystem2.compare Diamond.x Diamond.y))
      = 2 :=
  Diamond.card_reached2_xy

example :
    Fintype.card (Incidence.Missed (Diamond.codeSystem2.compare Diamond.x Diamond.y))
      = 2 :=
  Diamond.card_missed2_xy

example : Incidence.redundancy (Diamond.codeSystem2.compare Diamond.x Diamond.y) = 1 :=
  Diamond.redundancy2_xy

/-- README: …while the first reaches three, misses one, with redundancy
zero… -/
example :
    Fintype.card (Incidence.Reached (Diamond.codeSystem.compare Diamond.x Diamond.y))
      = 3 :=
  Diamond.card_reached_xy

example :
    Fintype.card (Incidence.Missed (Diamond.codeSystem.compare Diamond.x Diamond.y))
      = 1 :=
  Diamond.card_incidence_missed_xy

example : Incidence.redundancy (Diamond.codeSystem.compare Diamond.x Diamond.y) = 0 :=
  Diamond.redundancy_xy

/-- README: one comparison is injective, the other is not, under
identical complete observation. -/
example : Function.Injective (Diamond.codeSystem.compare Diamond.x Diamond.y) :=
  Diamond.compare_xy_injective

example : ¬Function.Injective (Diamond.codeSystem2.compare Diamond.x Diamond.y) :=
  Diamond.not_injective_compare2_xy

/-! ## The extension profile

The claims below correspond to the extension-profile paragraphs of the
"Order separation" section of `README.md`.
-/

/-- README: the extension profile sums to the domain size. -/
example {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (f : A → B) :
    ∑ b : B, Incidence.ext f b = Fintype.card A :=
  Incidence.sum_ext f

/-- README: a codomain value is reached exactly when its extension
count is positive… -/
example {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B) (b : B) :
    0 < Incidence.ext f b ↔ ∃ a, f a = b :=
  Incidence.ext_pos_iff f b

/-- README: …and missed exactly when it is zero. -/
example {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B) (b : B) :
    Incidence.ext f b = 0 ↔ ∀ a, f a ≠ b :=
  Incidence.ext_eq_zero_iff f b

/-- README: injectivity is exactly extension counts at most one… -/
example {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B) :
    Function.Injective f ↔ ∀ b, Incidence.ext f b ≤ 1 :=
  Incidence.injective_iff_ext_le_one f

/-- README: …surjectivity exactly positive counts… -/
example {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B) :
    Function.Surjective f ↔ ∀ b, 0 < Incidence.ext f b :=
  Incidence.surjective_iff_ext_pos f

/-- README: …bijectivity exactly counts one. -/
example {A B : Type*} [Fintype A] [DecidableEq B] (f : A → B) :
    Function.Bijective f ↔ ∀ b, Incidence.ext f b = 1 :=
  Incidence.bijective_iff_ext_eq_one f

/-- README: redundancy is the total fiber excess. -/
example {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (f : A → B) :
    Incidence.redundancy f = ∑ b : B, (Incidence.ext f b - 1) :=
  Incidence.redundancy_eq_sum_ext_sub_one f

/-- README: the reconstruction limit --- equal extension profiles are
exactly an equivalence of domains over the codomain; the conditioned
profile determines a finite map up to relabeling within its fibers. -/
example {A B C : Type*} [Fintype A] [DecidableEq B] [Fintype C]
    (f : A → B) (g : C → B) :
    (∀ b, Incidence.ext f b = Incidence.ext g b)
      ↔ ∃ e : A ≃ C, ∀ a, g (e a) = f a :=
  Incidence.ext_eq_iff_exists_equiv f g

/-- README: the scalar comparison term is only the coarse statistic of
the profile's total mass against the codomain size. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b : R) :
    F.comparisonTerm a b
      = Real.log ((Fintype.card (F.Compat a b) : ℝ)
          / ((∑ p : F.Compat a b,
              Incidence.ext (F.compare a b) p : ℕ) : ℝ)) :=
  F.comparisonTerm_eq_ext_sum a b

example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b c : R) :
    F.comparisonTerm3 a b c
      = Real.log ((Fintype.card (F.Compat3 a b c) : ℝ)
          / ((∑ t : F.Compat3 a b c,
              Incidence.ext (F.compare3 a b c) t : ℕ) : ℝ)) :=
  F.comparisonTerm3_eq_ext_sum a b c

/-- README: the profile determines a comparison map up to global-state
relabeling over the compatible locals. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b : R)
    {S T : Type*} [Fintype S] [Fintype T]
    (f : S → F.Compat a b) (g : T → F.Compat a b) :
    (∀ p, Incidence.ext f p = Incidence.ext g p)
      ↔ ∃ e : S ≃ T, ∀ s, g (e s) = f s :=
  F.compare_ext_eq_iff a b f g

example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b c : R)
    {S T : Type*} [Fintype S] [Fintype T]
    (f : S → F.Compat3 a b c) (g : T → F.Compat3 a b c) :
    (∀ t, Incidence.ext f t = Incidence.ext g t)
      ↔ ∃ e : S ≃ T, ∀ s, g (e s) = f s :=
  F.compare3_ext_eq_iff a b c f g

/-- README: the two diamond `(x, y)` scalar comparison terms agree. -/
example :
    Diamond.codeSystem2.comparisonTerm Diamond.x Diamond.y
      = Diamond.codeSystem.comparisonTerm Diamond.x Diamond.y :=
  Diamond.comparisonTerm_codeSystem2_xy

/-- README: the first profile is `{0, 1, 1, 1}`… -/
example :
    Fintype.card
      {p : Diamond.codeSystem.Compat Diamond.x Diamond.y //
        Incidence.ext (Diamond.codeSystem.compare Diamond.x Diamond.y) p = 1}
      = 3 :=
  Diamond.card_ext_xy_eq_one

example :
    Fintype.card
      {p : Diamond.codeSystem.Compat Diamond.x Diamond.y //
        Incidence.ext (Diamond.codeSystem.compare Diamond.x Diamond.y) p = 0}
      = 1 :=
  Diamond.card_ext_xy_eq_zero

/-- README: …the second is `{0, 0, 1, 2}`. -/
example :
    Fintype.card
      {p : Diamond.codeSystem2.Compat Diamond.x Diamond.y //
        Incidence.ext (Diamond.codeSystem2.compare Diamond.x Diamond.y) p = 2}
      = 1 :=
  Diamond.card_ext2_xy_eq_two

example :
    Fintype.card
      {p : Diamond.codeSystem2.Compat Diamond.x Diamond.y //
        Incidence.ext (Diamond.codeSystem2.compare Diamond.x Diamond.y) p = 1}
      = 1 :=
  Diamond.card_ext2_xy_eq_one

example :
    Fintype.card
      {p : Diamond.codeSystem2.Compat Diamond.x Diamond.y //
        Incidence.ext (Diamond.codeSystem2.compare Diamond.x Diamond.y) p = 0}
      = 2 :=
  Diamond.card_ext2_xy_eq_zero

/-- README: the profiles differ… -/
example :
    ¬∀ p : Diamond.codeSystem.Compat Diamond.x Diamond.y,
        Incidence.ext (Diamond.codeSystem.compare Diamond.x Diamond.y) p
          = Incidence.ext (Diamond.codeSystem2.compare Diamond.x Diamond.y) p :=
  Diamond.ext_compare_xy_ne

/-- README: …so by the reconstruction limit no relabeling of codewords
carries one comparison to the other: conditioning recovers exactly the
incidence that defect observation discarded. -/
example :
    ¬∃ e : Diamond.Code ≃ Diamond.Code,
        ∀ s, Diamond.codeSystem2.compare Diamond.x Diamond.y (e s)
          = Diamond.codeSystem.compare Diamond.x Diamond.y s :=
  Diamond.not_exists_relabel_xy

/-! ## Definiteness transfer and subsamples -/

/-- README: positive semidefiniteness of `c·J − M` forces conditional
negativity of `M`, because the forms agree up to sign on centered
vectors. -/
example {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (c : ℝ) {x : ι → ℝ} (hx : ∑ i, x i = 0) :
    dotProduct x ((Matrix.of (fun _ _ => c) - M).mulVec x) = -dotProduct x (M.mulVec x) :=
  dotProduct_const_sub_mulVec_of_sum_eq_zero M c hx

example {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (c : ℝ)
    (h : (Matrix.of (fun _ _ => c) - M).PosSemidef) : CondNegSemidef M :=
  condNegSemidef_of_posSemidef_const_sub c h

/-- README: conditional negativity and positive semidefiniteness pass to
every subsample. -/
example {ι κ : Type*} [Fintype ι] [Fintype κ] {K : ContextField R ℝ} {r : ι → R}
    (h : CondNegSemidef (defectMatrix K r)) (e : κ → ι) :
    CondNegSemidef (defectMatrix K (r ∘ e)) :=
  condNegSemidef_defectMatrix_comp h e

example {ι κ : Type*} [Fintype ι] [Fintype κ] {K : ContextField R ℝ} {r : ι → R}
    (h : (defectMatrix K r).PosSemidef) (e : κ → ι) :
    (defectMatrix K (r ∘ e)).PosSemidef :=
  defectMatrix_comp K r e ▸ h.submatrix e

/-! ## The telescope -/

/-- README: the peeling step without remainder. -/
example (K : ContextField R A) {d a : R} {l : List R} (h : supFam a l ⊓ d ≤ a) :
    defectFam K d (a :: l) = defectFam K a l + defect K (supFam a l) d :=
  defectFam_cons_of_inf_le K h

/-- README: a telescopic family's defect is its telescope, on any
lattice… -/
example (K : ContextField R A) {d : R} {l : List R} (h : Telescopic d l) :
    defectFam K d l = telescope K d l :=
  defectFam_eq_telescope K h

/-- README: …independent of the presentation. -/
example (K : ContextField R A) {d d' : R} {l l' : List R} (hp : (d :: l).Perm (d' :: l'))
    (h : Telescopic d l) (h' : Telescopic d' l') : telescope K d l = telescope K d' l' :=
  telescope_perm K hp h h'

/-- README: in a distributive lattice pairwise disjoint families
telescope, in any order. -/
example {D : Type*} [DistribLattice D] [OrderBot D] {d : D} {l : List D}
    (h : (d :: l).Pairwise Disjoint) : Telescopic d l :=
  telescopic_of_pairwise_disjoint h

example {D : Type*} [DistribLattice D] [OrderBot D] (K : ContextField D A) {d d' : D}
    {l l' : List D} (hp : (d :: l).Perm (d' :: l')) (h : (d :: l).Pairwise Disjoint) :
    telescope K d l = telescope K d' l' :=
  telescope_perm_of_pairwise_disjoint K hp h

/-- README: without distributivity pairwise disjointness does not
telescope. -/
example :
    Diamond.x ⊓ Diamond.y = Diamond.bot ∧ Diamond.x ⊓ Diamond.z = Diamond.bot ∧
      Diamond.y ⊓ Diamond.z = Diamond.bot ∧
      defectFam Diamond.height Diamond.z [Diamond.y, Diamond.x]
        ≠ telescope Diamond.height Diamond.z [Diamond.y, Diamond.x] :=
  Diamond.defectFam_height_ne_telescope

/-- README: on the arithmetic carrier disjointness is coprimality… -/
example {a b : Arith} : Disjoint a b ↔ Nat.Coprime (Arith.num a) (Arith.num b) :=
  Arith.disjoint_iff_coprime

/-- README: …a pairwise coprime family joins to its product… -/
example {d : Arith} {l : List Arith}
    (h : (d :: l).Pairwise fun a b => Nat.Coprime (Arith.num a) (Arith.num b)) :
    (Arith.num (supFam d l) : ℕ) = (Arith.num d : ℕ) * (l.map fun a => (Arith.num a : ℕ)).prod :=
  Arith.num_supFam_of_pairwise_coprime h

/-- README: …and its defect telescopes. -/
example (K : ContextField Arith A) {d : Arith} {l : List Arith}
    (h : (d :: l).Pairwise fun a b => Nat.Coprime (Arith.num a) (Arith.num b)) :
    defectFam K d l = telescope K d l :=
  Arith.defectFam_eq_telescope_of_pairwise_coprime K h

/-! ## Restriction systems are Amalgam restriction systems -/

/-- README: a finite restriction system is an Amalgam restriction system,
with the same restriction maps. -/
example {R : Type*} [Preorder R] (F : FiniteRestriction R) {a b : R} (h : a ≤ b)
    (s : F.states b) :
    F.toRestrictionSystem.State b = F.states b ∧ F.toRestrictionSystem.res h s = F.restrict h s :=
  ⟨F.toRestrictionSystem_state b, F.toRestrictionSystem_res h s⟩

/-- README: compatible pairs are the pullback of the restriction legs to
the meet… -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b : R) :
    F.Compat a b
      = Function.Pullback (F.toRestrictionSystem.res (inf_le_left : a ⊓ b ≤ a))
          (F.toRestrictionSystem.res inf_le_right) :=
  F.compat_eq_pullback a b

/-- README: …and the comparison is its universal map from the join. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b : R) :
    F.compare a b
      = Function.Pullback.lift (p := F.toRestrictionSystem.res (inf_le_left : a ⊓ b ≤ a))
          (q := F.toRestrictionSystem.res inf_le_right)
          (F.toRestrictionSystem.res le_sup_left) (F.toRestrictionSystem.res le_sup_right)
          fun s => (F.restrict_restrict _ _ s).trans (F.restrict_restrict _ _ s).symm :=
  F.compare_eq_lift a b

/-- README: compatible pairs and triples are compatible families, and the
comparisons are restriction from the join. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b : R) (s : F.states (a ⊔ b)) :
    F.compatEquivFamily a b (F.compare a b s)
      = F.toRestrictionSystem.restrict (FiniteRestriction.joinPair a b)
          (F.stateEquivFamily _ s) :=
  F.compatEquivFamily_compare a b s

example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b c : R)
    (s : F.states (a ⊔ b ⊔ c)) :
    F.compat3EquivFamily a b c (F.compare3 a b c s)
      = F.toRestrictionSystem.restrict (FiniteRestriction.joinTriple a b c)
          (F.stateEquivFamily _ s) :=
  F.compat3EquivFamily_compare3 a b c s

/-- README: over a lattice, compatibility is agreement at pairwise meets. -/
example {R : Type*} [Lattice R] (S : RestrictionSystem R) {ι : Type*} (F : ι → R)
    (x : ∀ i, S.State (F i)) :
    S.Compatible F x ↔
      ∀ i j, S.res (inf_le_left : F i ⊓ F j ≤ F i) (x i) = S.res inf_le_right (x j) :=
  compatible_iff_res_inf S F x

/-- README: compatible pairs fibered over the left state by the right
leg's fiber. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b : R) :
    Fintype.card (F.Compat a b)
      = ∑ s : F.states a,
          Fintype.card
            { u : F.states b // F.restrict inf_le_right u = F.restrict inf_le_left s } :=
  F.card_compat_eq_sum_fst a b

section Fiber

variable {X Y : Type*} [Fintype X] [DecidableEq Y] (f : X → Y)

/-- README: the extension profile is the fiber cardinality… -/
example (y : Y) : Incidence.ext f y = Nat.card { x // f x = y } :=
  Incidence.ext_eq_natCard_fiber f y

/-- README: …so the counting laws are Amalgam's fiber laws. -/
example (y : Y) : 0 < Incidence.ext f y ↔ y ∈ Set.range f :=
  (Incidence.ext_pos_iff_nonempty_fiber f y).trans (Function.nonempty_fiber_iff_mem_range f y)

example : Function.Injective f ↔ ∀ y, Incidence.ext f y ≤ 1 :=
  (Function.injective_iff_subsingleton_fiber f).trans
    (forall_congr' fun y => (Incidence.ext_le_one_iff_subsingleton_fiber f y).symm)

example : Function.Surjective f ↔ ∀ y, 0 < Incidence.ext f y :=
  (Function.surjective_iff_nonempty_fiber f).trans
    (forall_congr' fun y => (Incidence.ext_pos_iff_nonempty_fiber f y).symm)

example : Function.Bijective f ↔ ∀ y, Incidence.ext f y = 1 :=
  (Function.bijective_iff_nonempty_unique_fiber f).trans
    (forall_congr' fun y => (Incidence.ext_eq_one_iff_nonempty_unique_fiber f y).symm)

end Fiber

/-- README: a comparison's extension count is the number of global
states over the compatible pair. -/
example {R : Type*} [Lattice R] (F : FiniteRestriction R) (a b : R) (c : F.Compat a b) :
    Incidence.ext (F.compare a b) c
      = Fintype.card { s : F.states (a ⊔ b) //
          F.restrict le_sup_left s = c.1.1 ∧ F.restrict le_sup_right s = c.1.2 } :=
  Incidence.ext_compare_eq_card F a b c

end Descent.Status
