module

public import PaperLib.GroupTheory.Braid.BrieskornSaito

/-!
# Michel's Maximal Simple Divisors and Left/Right Garside Normal Forms

This module develops Michel's maximal simple left and right divisors $L(x)$ and $R(x)$ in an
arbitrary Artin–Tits positive braid monoid `TauCeti.ArtinMonoid M` associated with a Coxeter system
`cs : CoxeterSystem M W`, establishes their universal divisibility properties, Coxeter descent
criteria, identity and simple-element fixed-point characterizations, and left/right divisor
quotients, and constructs the canonical greedy left and right Garside normal forms
$\mathcal{N}_L(x)$ and $\mathcal{N}_R(x)$ together with existence, uniqueness, squared-generator
evaluations, and rank-two witnesses in type $A_2$.

## Main declarations

- `TauCeti.ArtinMonoid.IsMaxSimpleLeftDiv`, `TauCeti.ArtinMonoid.IsMaxSimpleRightDiv`,
  `TauCeti.ArtinMonoid.existsUnique_isMaxSimpleLeftDiv`,
  `TauCeti.ArtinMonoid.existsUnique_isMaxSimpleRightDiv`,
  `TauCeti.ArtinMonoid.isMaxSimpleRightDiv_reverseSymm_iff`: predicates for maximal simple left and
  right divisors, uniqueness, and word-reversal duality.
- `TauCeti.ArtinMonoid.maxSimpleLeftDiv`, `TauCeti.ArtinMonoid.maxSimpleRightDiv`,
  `TauCeti.ArtinMonoid.maxSimpleLeftQuot`, `TauCeti.ArtinMonoid.maxSimpleRightQuot`: Michel's
  maximal simple left and right divisors $L(x), R(x)$ and their unique quotients $q_L(x), q_R(x)$.
- `TauCeti.ArtinMonoid.leftDvd_maxSimpleLeftDiv_iff`,
  `TauCeti.ArtinMonoid.rightDvd_maxSimpleRightDiv_iff`,
  `TauCeti.ArtinMonoid.gen_leftDvd_iff_isLeftDescent_maxSimpleLeftDiv`,
  `TauCeti.ArtinMonoid.gen_rightDvd_iff_isRightDescent_maxSimpleRightDiv`,
  `TauCeti.ArtinMonoid.maxSimpleLeftDiv_eq_one_iff`,
  `TauCeti.ArtinMonoid.maxSimpleLeftDiv_eq_self_iff`,
  `TauCeti.ArtinMonoid.wordLen_maxSimpleLeftQuot_lt`: universal simple-divisibility criteria,
  Coxeter descent characterizations, identity/simple fixed-point criteria, and strict quotient
  length decrease.
- `TauCeti.ArtinMonoid.IsLeftGarsideNormalForm`, `TauCeti.ArtinMonoid.IsRightGarsideNormalForm`,
  `TauCeti.ArtinMonoid.leftGarsideNormalForm`, `TauCeti.ArtinMonoid.rightGarsideNormalForm`,
  `TauCeti.ArtinMonoid.existsUnique_isLeftGarsideNormalForm`,
  `TauCeti.ArtinMonoid.existsUnique_isRightGarsideNormalForm`: left and right Garside normal form
  predicates, greedy normal-form sequences, reversal duality, and existence and uniqueness.
- `TauCeti.ArtinMonoid.gen_sq_notMem_simpleElements`,
  `TauCeti.ArtinMonoid.leftGarsideNormalForm_gen_sq`,
  `TauCeti.ArtinMonoid.rightGarsideNormalForm_gen_sq`,
  `TauCeti.ArtinMonoid.isLeftGarsideNormalForm_gen_zero_sq_A2`,
  `TauCeti.ArtinMonoid.not_isLeftGarsideNormalForm_pair_gen_A2`: squared-generator normal forms and
  concrete positive and negative witnesses in `ArtinMonoid (CoxeterMatrix.A 2)`.
-/

@[expose] public section

namespace TauCeti.ArtinMonoid

section MaximalSimpleDivisors

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- An element `u : ArtinMonoid M` is Michel's maximal simple left divisor of `x` with respect to
`cs : CoxeterSystem M W` if `u ∈ SimpleElements cs`, `u` left-divides `x`, and every simple left
divisor of `x` left-divides `u`. -/
def IsMaxSimpleLeftDiv (cs : CoxeterSystem M W) (x u : ArtinMonoid M) : Prop :=
  u ∈ SimpleElements cs ∧ Monoid.LeftDvd u x ∧
    ∀ w ∈ SimpleElements cs, Monoid.LeftDvd w x → Monoid.LeftDvd w u

/-- Definitional characterization of `IsMaxSimpleLeftDiv cs x u`. -/
@[simp, grind =] theorem isMaxSimpleLeftDiv_iff (cs : CoxeterSystem M W) (x u : ArtinMonoid M) :
    IsMaxSimpleLeftDiv cs x u ↔
      u ∈ SimpleElements cs ∧ Monoid.LeftDvd u x ∧
        ∀ w ∈ SimpleElements cs, Monoid.LeftDvd w x → Monoid.LeftDvd w u := Iff.rfl

/-- Every maximal simple left divisor of `x` belongs to `SimpleElements cs`. -/
theorem IsMaxSimpleLeftDiv.mem_simpleElements {cs : CoxeterSystem M W} {x u : ArtinMonoid M}
    (h : IsMaxSimpleLeftDiv cs x u) : u ∈ SimpleElements cs := h.1

/-- Every maximal simple left divisor of `x` left-divides `x`. -/
theorem IsMaxSimpleLeftDiv.leftDvd {cs : CoxeterSystem M W} {x u : ArtinMonoid M}
    (h : IsMaxSimpleLeftDiv cs x u) : Monoid.LeftDvd u x := h.2.1

/-- Any two maximal simple left divisors of `x : ArtinMonoid M` are equal. -/
theorem IsMaxSimpleLeftDiv.unique {cs : CoxeterSystem M W} {x u₁ u₂ : ArtinMonoid M}
    (h₁ : IsMaxSimpleLeftDiv cs x u₁) (h₂ : IsMaxSimpleLeftDiv cs x u₂) : u₁ = u₂ :=
  Monoid.leftDvd_antisymm (hasNoNontrivialUnit M) (h₂.2.2 u₁ h₁.1 h₁.2.1) (h₁.2.2 u₂ h₂.1 h₂.2.1)

/-- An element `u : ArtinMonoid M` is Michel's maximal simple right divisor of `x` with respect to
`cs : CoxeterSystem M W` if `u ∈ SimpleElements cs`, `u` right-divides `x`, and every simple right
divisor of `x` right-divides `u`. -/
def IsMaxSimpleRightDiv (cs : CoxeterSystem M W) (x u : ArtinMonoid M) : Prop :=
  u ∈ SimpleElements cs ∧ Monoid.RightDvd x u ∧
    ∀ w ∈ SimpleElements cs, Monoid.RightDvd x w → Monoid.RightDvd u w

/-- Definitional characterization of `IsMaxSimpleRightDiv cs x u`. -/
@[simp, grind =] theorem isMaxSimpleRightDiv_iff (cs : CoxeterSystem M W) (x u : ArtinMonoid M) :
    IsMaxSimpleRightDiv cs x u ↔
      u ∈ SimpleElements cs ∧ Monoid.RightDvd x u ∧
        ∀ w ∈ SimpleElements cs, Monoid.RightDvd x w → Monoid.RightDvd u w := Iff.rfl

/-- Every maximal simple right divisor of `x` belongs to `SimpleElements cs`. -/
theorem IsMaxSimpleRightDiv.mem_simpleElements {cs : CoxeterSystem M W} {x u : ArtinMonoid M}
    (h : IsMaxSimpleRightDiv cs x u) : u ∈ SimpleElements cs := h.1

/-- Every maximal simple right divisor of `x` right-divides `x`. -/
theorem IsMaxSimpleRightDiv.rightDvd {cs : CoxeterSystem M W} {x u : ArtinMonoid M}
    (h : IsMaxSimpleRightDiv cs x u) : Monoid.RightDvd x u := h.2.1

/-- Any two maximal simple right divisors of `x : ArtinMonoid M` are equal. -/
theorem IsMaxSimpleRightDiv.unique {cs : CoxeterSystem M W} {x u₁ u₂ : ArtinMonoid M}
    (h₁ : IsMaxSimpleRightDiv cs x u₁) (h₂ : IsMaxSimpleRightDiv cs x u₂) : u₁ = u₂ :=
  Monoid.rightDvd_antisymm (hasNoNontrivialUnit M) (h₁.2.2 u₂ h₂.1 h₂.2.1) (h₂.2.2 u₁ h₁.1 h₁.2.1)

/-- Word reversal exchanges `IsMaxSimpleLeftDiv` and `IsMaxSimpleRightDiv` on `ArtinMonoid M`. -/
@[grind =]
theorem isMaxSimpleRightDiv_reverseSymm_iff (cs : CoxeterSystem M W) (x u : ArtinMonoid M) :
    IsMaxSimpleRightDiv cs (reverseSymm M x) (reverseSymm M u) ↔ IsMaxSimpleLeftDiv cs x u := by
  simp only [isMaxSimpleRightDiv_iff, isMaxSimpleLeftDiv_iff, reverseSymm_mem_simpleElements_iff,
    rightDvd_reverseSymm_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h w hw hwx ↦ ?_, fun h w hw hwx ↦ ?_⟩
  · exact rightDvd_reverseSymm_iff.mp (h (reverseSymm M w)
      (reverseSymm_mem_simpleElements_iff.mpr hw) (rightDvd_reverseSymm_iff.mpr hwx))
  · rw [← reverseSymm_reverseSymm w, rightDvd_reverseSymm_iff] at hwx ⊢
    exact h (reverseSymm M w) (reverseSymm_mem_simpleElements_iff.mpr hw) hwx

/-- Word reversal exchanges `IsMaxSimpleRightDiv` and `IsMaxSimpleLeftDiv` on `ArtinMonoid M`. -/
@[grind =]
theorem isMaxSimpleLeftDiv_reverseSymm_iff (cs : CoxeterSystem M W) (x u : ArtinMonoid M) :
    IsMaxSimpleLeftDiv cs (reverseSymm M x) (reverseSymm M u) ↔ IsMaxSimpleRightDiv cs x u := by
  rw [← isMaxSimpleRightDiv_reverseSymm_iff, reverseSymm_reverseSymm, reverseSymm_reverseSymm]

/-- Michel's maximal simple left divisor $L(x) \in \mathbf{S}(W)$ of `x : ArtinMonoid M` with
respect to `cs : CoxeterSystem M W`. -/
noncomputable def maxSimpleLeftDiv (cs : CoxeterSystem M W) (x : ArtinMonoid M) : ArtinMonoid M :=
  (exists_isMaxSimpleLeftDiv cs x).choose

/-- Definitional formula for `maxSimpleLeftDiv cs x` via `exists_isMaxSimpleLeftDiv`. -/
theorem maxSimpleLeftDiv_def (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    maxSimpleLeftDiv cs x = (exists_isMaxSimpleLeftDiv cs x).choose := rfl

/-- `maxSimpleLeftDiv cs x` satisfies `IsMaxSimpleLeftDiv cs x`. -/
theorem isMaxSimpleLeftDiv_maxSimpleLeftDiv (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    IsMaxSimpleLeftDiv cs x (maxSimpleLeftDiv cs x) := by
  rcases (exists_isMaxSimpleLeftDiv cs x).choose_spec with ⟨hmem, hdvd, hmax⟩
  exact ⟨hmem, hdvd, hmax⟩

/-- Any maximal simple left divisor of `x` equals `maxSimpleLeftDiv cs x`. -/
theorem IsMaxSimpleLeftDiv.eq_maxSimpleLeftDiv {cs : CoxeterSystem M W} {x u : ArtinMonoid M}
    (h : IsMaxSimpleLeftDiv cs x u) : u = maxSimpleLeftDiv cs x :=
  h.unique (isMaxSimpleLeftDiv_maxSimpleLeftDiv cs x)

/-- Characterization of `IsMaxSimpleLeftDiv` as equality with `maxSimpleLeftDiv cs x`. -/
theorem isMaxSimpleLeftDiv_iff_eq (cs : CoxeterSystem M W) (x u : ArtinMonoid M) :
    IsMaxSimpleLeftDiv cs x u ↔ u = maxSimpleLeftDiv cs x :=
  ⟨IsMaxSimpleLeftDiv.eq_maxSimpleLeftDiv, fun h ↦ h ▸ isMaxSimpleLeftDiv_maxSimpleLeftDiv cs x⟩

/-- Every positive braid `x : ArtinMonoid M` admits a unique maximal simple left divisor. -/
theorem existsUnique_isMaxSimpleLeftDiv (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    ∃! u : ArtinMonoid M, IsMaxSimpleLeftDiv cs x u :=
  ⟨maxSimpleLeftDiv cs x, isMaxSimpleLeftDiv_maxSimpleLeftDiv cs x,
    fun _ hu ↦ hu.eq_maxSimpleLeftDiv⟩

/-- Michel's maximal simple right divisor $R(x) = L(x^{\mathrm{rev}})^{\mathrm{rev}} \in
\mathbf{S}(W)$ of `x : ArtinMonoid M` with respect to `cs : CoxeterSystem M W`. -/
noncomputable def maxSimpleRightDiv (cs : CoxeterSystem M W) (x : ArtinMonoid M) : ArtinMonoid M :=
  reverseSymm M (maxSimpleLeftDiv cs (reverseSymm M x))

/-- Definitional formula for `maxSimpleRightDiv cs x` via word reversal of `maxSimpleLeftDiv`. -/
theorem maxSimpleRightDiv_def (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    maxSimpleRightDiv cs x = reverseSymm M (maxSimpleLeftDiv cs (reverseSymm M x)) := rfl

/-- `maxSimpleRightDiv cs x` satisfies `IsMaxSimpleRightDiv cs x`. -/
theorem isMaxSimpleRightDiv_maxSimpleRightDiv (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    IsMaxSimpleRightDiv cs x (maxSimpleRightDiv cs x) := by
  have h := (isMaxSimpleRightDiv_reverseSymm_iff cs (reverseSymm M x)
    (maxSimpleLeftDiv cs (reverseSymm M x))).mpr
    (isMaxSimpleLeftDiv_maxSimpleLeftDiv cs (reverseSymm M x))
  rwa [reverseSymm_reverseSymm, ← maxSimpleRightDiv_def] at h

/-- Any maximal simple right divisor of `x` equals `maxSimpleRightDiv cs x`. -/
theorem IsMaxSimpleRightDiv.eq_maxSimpleRightDiv {cs : CoxeterSystem M W} {x u : ArtinMonoid M}
    (h : IsMaxSimpleRightDiv cs x u) : u = maxSimpleRightDiv cs x :=
  h.unique (isMaxSimpleRightDiv_maxSimpleRightDiv cs x)

/-- Characterization of `IsMaxSimpleRightDiv` as equality with `maxSimpleRightDiv cs x`. -/
theorem isMaxSimpleRightDiv_iff_eq (cs : CoxeterSystem M W) (x u : ArtinMonoid M) :
    IsMaxSimpleRightDiv cs x u ↔ u = maxSimpleRightDiv cs x :=
  ⟨IsMaxSimpleRightDiv.eq_maxSimpleRightDiv,
    fun h ↦ h ▸ isMaxSimpleRightDiv_maxSimpleRightDiv cs x⟩

/-- Every positive braid `x : ArtinMonoid M` admits a unique maximal simple right divisor. -/
theorem existsUnique_isMaxSimpleRightDiv (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    ∃! u : ArtinMonoid M, IsMaxSimpleRightDiv cs x u :=
  ⟨maxSimpleRightDiv cs x, isMaxSimpleRightDiv_maxSimpleRightDiv cs x,
    fun _ hu ↦ hu.eq_maxSimpleRightDiv⟩

/-- Word reversal sends `maxSimpleRightDiv cs x` to `maxSimpleLeftDiv cs (reverseSymm M x)`. -/
@[simp, grind =]
theorem reverseSymm_maxSimpleRightDiv (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    reverseSymm M (maxSimpleRightDiv cs x) = maxSimpleLeftDiv cs (reverseSymm M x) := by
  rw [maxSimpleRightDiv_def, reverseSymm_reverseSymm]

/-- Word reversal sends `maxSimpleLeftDiv cs x` to `maxSimpleRightDiv cs (reverseSymm M x)`. -/
@[simp, grind =]
theorem reverseSymm_maxSimpleLeftDiv (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    reverseSymm M (maxSimpleLeftDiv cs x) = maxSimpleRightDiv cs (reverseSymm M x) := by
  rw [maxSimpleRightDiv_def, reverseSymm_reverseSymm]

/-- `maxSimpleLeftDiv cs x` belongs to `SimpleElements cs`. -/
@[simp] theorem maxSimpleLeftDiv_mem_simpleElements (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    maxSimpleLeftDiv cs x ∈ SimpleElements cs := (isMaxSimpleLeftDiv_maxSimpleLeftDiv cs x).1

/-- `maxSimpleLeftDiv cs x` left-divides `x`. -/
theorem maxSimpleLeftDiv_leftDvd (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    Monoid.LeftDvd (maxSimpleLeftDiv cs x) x := (isMaxSimpleLeftDiv_maxSimpleLeftDiv cs x).2.1

/-- `maxSimpleRightDiv cs x` belongs to `SimpleElements cs`. -/
@[simp] theorem maxSimpleRightDiv_mem_simpleElements (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    maxSimpleRightDiv cs x ∈ SimpleElements cs := (isMaxSimpleRightDiv_maxSimpleRightDiv cs x).1

/-- `maxSimpleRightDiv cs x` right-divides `x`. -/
theorem maxSimpleRightDiv_rightDvd (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    Monoid.RightDvd x (maxSimpleRightDiv cs x) := (isMaxSimpleRightDiv_maxSimpleRightDiv cs x).2.1

/-- The unique left-divisor quotient $q_L(x) \in B^+(M)$ satisfying
`maxSimpleLeftDiv cs x * maxSimpleLeftQuot cs x = x`. -/
noncomputable def maxSimpleLeftQuot (cs : CoxeterSystem M W) (x : ArtinMonoid M) : ArtinMonoid M :=
  ((Monoid.leftDvd_iff (maxSimpleLeftDiv cs x) x).mp (maxSimpleLeftDiv_leftDvd cs x)).choose

/-- Definitional formula for `maxSimpleLeftQuot cs x` as the chosen left-divisibility cofactor. -/
theorem maxSimpleLeftQuot_def (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    maxSimpleLeftQuot cs x =
      ((Monoid.leftDvd_iff (maxSimpleLeftDiv cs x) x).mp (maxSimpleLeftDiv_leftDvd cs x)).choose :=
  rfl

/-- Defining factorization `maxSimpleLeftDiv cs x * maxSimpleLeftQuot cs x = x`. -/
@[simp, grind =]
theorem maxSimpleLeftDiv_mul_maxSimpleLeftQuot (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    maxSimpleLeftDiv cs x * maxSimpleLeftQuot cs x = x :=
  ((Monoid.leftDvd_iff (maxSimpleLeftDiv cs x) x).mp
    (maxSimpleLeftDiv_leftDvd cs x)).choose_spec.symm

/-- Left-cancellative characterization of `maxSimpleLeftQuot cs x`:
`maxSimpleLeftDiv cs x * q = x ↔ q = maxSimpleLeftQuot cs x`. -/
theorem mul_eq_iff_eq_maxSimpleLeftQuot (cs : CoxeterSystem M W) (x q : ArtinMonoid M) :
    maxSimpleLeftDiv cs x * q = x ↔ q = maxSimpleLeftQuot cs x :=
  ⟨fun h ↦ mul_left_cancel (h.trans (maxSimpleLeftDiv_mul_maxSimpleLeftQuot cs x).symm),
    fun h ↦ h ▸ maxSimpleLeftDiv_mul_maxSimpleLeftQuot cs x⟩

/-- Existence and uniqueness of the left-divisor quotient $q_L(x)$ satisfying $L(x) q = x$. -/
theorem existsUnique_maxSimpleLeftQuot (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    ∃! q : ArtinMonoid M, maxSimpleLeftDiv cs x * q = x :=
  ⟨maxSimpleLeftQuot cs x, maxSimpleLeftDiv_mul_maxSimpleLeftQuot cs x,
    fun _ hq ↦ (mul_eq_iff_eq_maxSimpleLeftQuot cs x _).mp hq⟩

/-- The unique right-divisor quotient $q_R(x) \in B^+(M)$ satisfying
`maxSimpleRightQuot cs x * maxSimpleRightDiv cs x = x`. -/
noncomputable def maxSimpleRightQuot (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    ArtinMonoid M := reverseSymm M (maxSimpleLeftQuot cs (reverseSymm M x))

/-- Definitional formula for `maxSimpleRightQuot cs x` via word reversal of
`maxSimpleLeftQuot`. -/
theorem maxSimpleRightQuot_def (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    maxSimpleRightQuot cs x = reverseSymm M (maxSimpleLeftQuot cs (reverseSymm M x)) := rfl

/-- Defining factorization `maxSimpleRightQuot cs x * maxSimpleRightDiv cs x = x`. -/
@[simp, grind =]
theorem maxSimpleRightQuot_mul_maxSimpleRightDiv (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    maxSimpleRightQuot cs x * maxSimpleRightDiv cs x = x := by
  rw [maxSimpleRightQuot_def, maxSimpleRightDiv_def, ← reverseSymm_mul,
    maxSimpleLeftDiv_mul_maxSimpleLeftQuot, reverseSymm_reverseSymm]

/-- Right-cancellative characterization of `maxSimpleRightQuot cs x`:
`q * maxSimpleRightDiv cs x = x ↔ q = maxSimpleRightQuot cs x`. -/
theorem mul_eq_iff_eq_maxSimpleRightQuot (cs : CoxeterSystem M W) (x q : ArtinMonoid M) :
    q * maxSimpleRightDiv cs x = x ↔ q = maxSimpleRightQuot cs x :=
  ⟨fun h ↦ mul_right_cancel (h.trans (maxSimpleRightQuot_mul_maxSimpleRightDiv cs x).symm),
    fun h ↦ h ▸ maxSimpleRightQuot_mul_maxSimpleRightDiv cs x⟩

/-- Existence and uniqueness of the right-divisor quotient $q_R(x)$ satisfying $q R(x) = x$. -/
theorem existsUnique_maxSimpleRightQuot (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    ∃! q : ArtinMonoid M, q * maxSimpleRightDiv cs x = x :=
  ⟨maxSimpleRightQuot cs x, maxSimpleRightQuot_mul_maxSimpleRightDiv cs x,
    fun _ hq ↦ (mul_eq_iff_eq_maxSimpleRightQuot cs x _).mp hq⟩

/-- Universal property of `maxSimpleLeftDiv`: a simple element `w ∈ SimpleElements cs` left-divides
`maxSimpleLeftDiv cs x` if and only if `w` left-divides `x`. -/
theorem leftDvd_maxSimpleLeftDiv_iff {cs : CoxeterSystem M W} {x w : ArtinMonoid M}
    (hw : w ∈ SimpleElements cs) :
    Monoid.LeftDvd w (maxSimpleLeftDiv cs x) ↔ Monoid.LeftDvd w x :=
  ⟨fun h ↦ Monoid.leftDvd_trans h (maxSimpleLeftDiv_leftDvd cs x),
    (isMaxSimpleLeftDiv_maxSimpleLeftDiv cs x).2.2 w hw⟩

/-- Universal property of `maxSimpleRightDiv`: a simple element `w ∈ SimpleElements cs`
right-divides `maxSimpleRightDiv cs x` if and only if `w` right-divides `x`. -/
theorem rightDvd_maxSimpleRightDiv_iff {cs : CoxeterSystem M W} {x w : ArtinMonoid M}
    (hw : w ∈ SimpleElements cs) :
    Monoid.RightDvd (maxSimpleRightDiv cs x) w ↔ Monoid.RightDvd x w :=
  ⟨fun h ↦ Monoid.rightDvd_trans (maxSimpleRightDiv_rightDvd cs x) h,
    (isMaxSimpleRightDiv_maxSimpleRightDiv cs x).2.2 w hw⟩

/-- Standard-generator left divisibility through `maxSimpleLeftDiv`: `gen M i` left-divides `x` iff
`gen M i` left-divides `maxSimpleLeftDiv cs x`. -/
theorem gen_leftDvd_iff_leftDvd_maxSimpleLeftDiv (cs : CoxeterSystem M W) (x : ArtinMonoid M)
    (i : B) :
    Monoid.LeftDvd (gen M i) x ↔ Monoid.LeftDvd (gen M i) (maxSimpleLeftDiv cs x) :=
  (leftDvd_maxSimpleLeftDiv_iff (gen_mem_simpleElements cs i)).symm

/-- Coxeter left-descent criterion for positive braids: `gen M i` left-divides `x` iff `i` is a
left descent of `toCoxeterGroup cs (maxSimpleLeftDiv cs x)`. -/
theorem gen_leftDvd_iff_isLeftDescent_maxSimpleLeftDiv (cs : CoxeterSystem M W)
    (x : ArtinMonoid M) (i : B) :
    Monoid.LeftDvd (gen M i) x ↔
      cs.IsLeftDescent (toCoxeterGroup cs (maxSimpleLeftDiv cs x)) i :=
  (gen_leftDvd_iff_leftDvd_maxSimpleLeftDiv cs x i).trans
    (gen_leftDvd_iff_isLeftDescent (maxSimpleLeftDiv_mem_simpleElements cs x) i)

/-- Explicit Coxeter-length left-divisibility criterion: `gen M i` left-divides `x` iff
`cs.length (cs.simple i * toCoxeterGroup cs (maxSimpleLeftDiv cs x)) <
cs.length (toCoxeterGroup cs (maxSimpleLeftDiv cs x))`. -/
theorem gen_leftDvd_iff_length_mul_lt_maxSimpleLeftDiv (cs : CoxeterSystem M W)
    (x : ArtinMonoid M) (i : B) :
    Monoid.LeftDvd (gen M i) x ↔
      cs.length (cs.simple i * toCoxeterGroup cs (maxSimpleLeftDiv cs x)) <
        cs.length (toCoxeterGroup cs (maxSimpleLeftDiv cs x)) :=
  gen_leftDvd_iff_isLeftDescent_maxSimpleLeftDiv cs x i

/-- Standard-generator right divisibility through `maxSimpleRightDiv`: `gen M i` right-divides `x`
iff `gen M i` right-divides `maxSimpleRightDiv cs x`. -/
theorem gen_rightDvd_iff_rightDvd_maxSimpleRightDiv (cs : CoxeterSystem M W) (x : ArtinMonoid M)
    (i : B) :
    Monoid.RightDvd x (gen M i) ↔ Monoid.RightDvd (maxSimpleRightDiv cs x) (gen M i) :=
  (rightDvd_maxSimpleRightDiv_iff (gen_mem_simpleElements cs i)).symm

/-- Coxeter right-descent criterion for positive braids: `gen M i` right-divides `x` iff `i` is a
right descent of `toCoxeterGroup cs (maxSimpleRightDiv cs x)`. -/
theorem gen_rightDvd_iff_isRightDescent_maxSimpleRightDiv (cs : CoxeterSystem M W)
    (x : ArtinMonoid M) (i : B) :
    Monoid.RightDvd x (gen M i) ↔
      cs.IsRightDescent (toCoxeterGroup cs (maxSimpleRightDiv cs x)) i :=
  (gen_rightDvd_iff_rightDvd_maxSimpleRightDiv cs x i).trans
    (gen_rightDvd_iff_isRightDescent (maxSimpleRightDiv_mem_simpleElements cs x) i)

/-- Explicit Coxeter-length right-divisibility criterion: `gen M i` right-divides `x` iff
`cs.length (toCoxeterGroup cs (maxSimpleRightDiv cs x) * cs.simple i) <
cs.length (toCoxeterGroup cs (maxSimpleRightDiv cs x))`. -/
theorem gen_rightDvd_iff_length_mul_lt_maxSimpleRightDiv (cs : CoxeterSystem M W)
    (x : ArtinMonoid M) (i : B) :
    Monoid.RightDvd x (gen M i) ↔
      cs.length (toCoxeterGroup cs (maxSimpleRightDiv cs x) * cs.simple i) <
        cs.length (toCoxeterGroup cs (maxSimpleRightDiv cs x)) :=
  gen_rightDvd_iff_isRightDescent_maxSimpleRightDiv cs x i

/-- The maximal simple left divisor of `1` is `1`. -/
@[simp, grind =]
theorem maxSimpleLeftDiv_one (cs : CoxeterSystem M W) : maxSimpleLeftDiv cs 1 = 1 :=
  (Monoid.leftDvd_one_iff (hasNoNontrivialUnit M) _).mp (maxSimpleLeftDiv_leftDvd cs 1)

/-- The maximal simple right divisor of `1` is `1`. -/
@[simp, grind =]
theorem maxSimpleRightDiv_one (cs : CoxeterSystem M W) : maxSimpleRightDiv cs 1 = 1 := by
  rw [maxSimpleRightDiv_def, reverseSymm_one, maxSimpleLeftDiv_one, reverseSymm_one]

/-- The left-divisor quotient of `1` is `1`. -/
@[simp, grind =]
theorem maxSimpleLeftQuot_one (cs : CoxeterSystem M W) : maxSimpleLeftQuot cs 1 = 1 :=
  ((mul_eq_iff_eq_maxSimpleLeftQuot cs 1 1).mp (by rw [maxSimpleLeftDiv_one, mul_one])).symm

/-- `maxSimpleLeftDiv cs x = 1` if and only if `x = 1`. -/
@[simp, grind =] theorem maxSimpleLeftDiv_eq_one_iff (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    maxSimpleLeftDiv cs x = 1 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ maxSimpleLeftDiv_one cs⟩
  by_contra hx
  obtain ⟨i, hi⟩ := exists_gen_leftDvd_of_ne_one hx
  have hi' := (gen_leftDvd_iff_leftDvd_maxSimpleLeftDiv cs x i).mp hi
  rw [h] at hi'
  exact gen_ne_one M i ((Monoid.leftDvd_one_iff (hasNoNontrivialUnit M) _).mp hi')

/-- `maxSimpleRightDiv cs x = 1` if and only if `x = 1`. -/
@[simp, grind =]
theorem maxSimpleRightDiv_eq_one_iff (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    maxSimpleRightDiv cs x = 1 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ maxSimpleRightDiv_one cs⟩
  have h' : maxSimpleLeftDiv cs (reverseSymm M x) = 1 := by
    simpa only [reverseSymm_maxSimpleRightDiv, reverseSymm_one] using congrArg (reverseSymm M) h
  exact reverseSymm_injective M
    (((maxSimpleLeftDiv_eq_one_iff cs _).mp h').trans (reverseSymm_one M).symm)

/-- Every simple element `x ∈ SimpleElements cs` is fixed by `maxSimpleLeftDiv cs`. -/
theorem maxSimpleLeftDiv_of_mem_simpleElements {cs : CoxeterSystem M W} {x : ArtinMonoid M}
    (hx : x ∈ SimpleElements cs) : maxSimpleLeftDiv cs x = x :=
  Monoid.leftDvd_antisymm (hasNoNontrivialUnit M) (maxSimpleLeftDiv_leftDvd cs x)
    ((leftDvd_maxSimpleLeftDiv_iff hx).mpr (Monoid.leftDvd_refl x))

/-- Every simple element `x ∈ SimpleElements cs` is fixed by `maxSimpleRightDiv cs`. -/
theorem maxSimpleRightDiv_of_mem_simpleElements {cs : CoxeterSystem M W} {x : ArtinMonoid M}
    (hx : x ∈ SimpleElements cs) : maxSimpleRightDiv cs x = x := by
  rw [maxSimpleRightDiv_def,
    maxSimpleLeftDiv_of_mem_simpleElements (reverseSymm_mem_simpleElements_iff.mpr hx),
    reverseSymm_reverseSymm]

/-- Fixed-point characterization of `maxSimpleLeftDiv`: `maxSimpleLeftDiv cs x = x` if and only if
`x ∈ SimpleElements cs`. -/
theorem maxSimpleLeftDiv_eq_self_iff (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    maxSimpleLeftDiv cs x = x ↔ x ∈ SimpleElements cs :=
  ⟨fun h ↦ h ▸ maxSimpleLeftDiv_mem_simpleElements cs x, maxSimpleLeftDiv_of_mem_simpleElements⟩

/-- Fixed-point characterization of `maxSimpleRightDiv`: `maxSimpleRightDiv cs x = x` iff
`x ∈ SimpleElements cs`. -/
theorem maxSimpleRightDiv_eq_self_iff (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    maxSimpleRightDiv cs x = x ↔ x ∈ SimpleElements cs :=
  ⟨fun h ↦ h ▸ maxSimpleRightDiv_mem_simpleElements cs x, maxSimpleRightDiv_of_mem_simpleElements⟩

/-- Every Matsumoto lift `simpleLift cs w` is fixed by `maxSimpleLeftDiv cs`. -/
@[simp, grind =] theorem maxSimpleLeftDiv_simpleLift (cs : CoxeterSystem M W) (w : W) :
    maxSimpleLeftDiv cs (simpleLift cs w) = simpleLift cs w :=
  maxSimpleLeftDiv_of_mem_simpleElements (simpleLift_mem_simpleElements cs w)

/-- Every Matsumoto lift `simpleLift cs w` is fixed by `maxSimpleRightDiv cs`. -/
@[simp, grind =] theorem maxSimpleRightDiv_simpleLift (cs : CoxeterSystem M W) (w : W) :
    maxSimpleRightDiv cs (simpleLift cs w) = simpleLift cs w :=
  maxSimpleRightDiv_of_mem_simpleElements (simpleLift_mem_simpleElements cs w)

/-- Every standard generator `gen M i` is fixed by `maxSimpleLeftDiv cs`. -/
@[simp, grind =] theorem maxSimpleLeftDiv_gen (cs : CoxeterSystem M W) (i : B) :
    maxSimpleLeftDiv cs (gen M i) = gen M i :=
  maxSimpleLeftDiv_of_mem_simpleElements (gen_mem_simpleElements cs i)

/-- Every standard generator `gen M i` is fixed by `maxSimpleRightDiv cs`. -/
@[simp, grind =] theorem maxSimpleRightDiv_gen (cs : CoxeterSystem M W) (i : B) :
    maxSimpleRightDiv cs (gen M i) = gen M i :=
  maxSimpleRightDiv_of_mem_simpleElements (gen_mem_simpleElements cs i)

/-- Every simple element `x ∈ SimpleElements cs` has left-divisor quotient `1`. -/
theorem maxSimpleLeftQuot_of_mem_simpleElements {cs : CoxeterSystem M W} {x : ArtinMonoid M}
    (hx : x ∈ SimpleElements cs) : maxSimpleLeftQuot cs x = 1 :=
  ((mul_eq_iff_eq_maxSimpleLeftQuot cs x 1).mp
    (by rw [maxSimpleLeftDiv_of_mem_simpleElements hx, mul_one])).symm

/-- Every standard generator `gen M i` has left-divisor quotient `1`. -/
@[simp, grind =] theorem maxSimpleLeftQuot_gen (cs : CoxeterSystem M W) (i : B) :
    maxSimpleLeftQuot cs (gen M i) = 1 :=
  maxSimpleLeftQuot_of_mem_simpleElements (gen_mem_simpleElements cs i)

/-- Whenever `x ≠ 1`, the left-divisor quotient `maxSimpleLeftQuot cs x` has strictly smaller
positive word length than `x`. -/
theorem wordLen_maxSimpleLeftQuot_lt (cs : CoxeterSystem M W) {x : ArtinMonoid M} (hx : x ≠ 1) :
    wordLen M (maxSimpleLeftQuot cs x) < wordLen M x := by
  have hL_ne : maxSimpleLeftDiv cs x ≠ 1 := mt (maxSimpleLeftDiv_eq_one_iff cs x).mp hx
  have hL_pos : 0 < wordLen M (maxSimpleLeftDiv cs x) :=
    Nat.pos_of_ne_zero (mt wordLen_eq_zero_iff.mp hL_ne)
  have hmul := congrArg (wordLen M) (maxSimpleLeftDiv_mul_maxSimpleLeftQuot cs x)
  rw [wordLen_mul] at hmul
  omega

end MaximalSimpleDivisors

section ListReversalHelpers

variable {B : Type*}

private lemma getLast_mem_drop {α : Type*} :
    ∀ (s : List α) (r : ℕ), r < s.length → ∀ (hs : s ≠ []), s.getLast hs ∈ s.drop r
  | [], _, hr, _ => by simp at hr
  | s, 0, _, hs => List.getLast_mem hs
  | [_], _ + 1, hr, _ => by simp at hr
  | _ :: b :: s, r + 1, hr, _ =>
    getLast_mem_drop (b :: s) r (Nat.lt_of_succ_lt_succ hr) (List.cons_ne_nil b s)

private lemma drop_eq_singleton_of_succ_eq_length {α : Type*} :
    ∀ (s : List α) (r : ℕ) (hr : r < s.length), r + 1 = s.length → s.drop r = [s[r]]
  | [], _, hr, _ => by simp at hr
  | _ :: s, 0, _, heq => by
    have hs : s = [] := List.eq_nil_of_length_eq_zero <| by
      simp only [List.length_cons] at heq; omega
    subst hs; rfl
  | _ :: s, r + 1, hr, heq =>
    drop_eq_singleton_of_succ_eq_length s r (Nat.lt_of_succ_lt_succ hr)
      (by simp only [List.length_cons] at heq; omega)

/-- In `ArtinMonoid M`, a list has product `1` if and only if every entry equals `1`. -/
theorem list_prod_eq_one_iff {M : CoxeterMatrix B} {l : List (ArtinMonoid M)} :
    l.prod = 1 ↔ ∀ u ∈ l, u = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    refine ⟨fun h u hu ↦ ?_, fun h ↦ ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hul
      · exact (hasNoNontrivialUnit M).eq_one_left h
      · exact ih.mp ((hasNoNontrivialUnit M).eq_one_right h) u hul
    · rw [h a (List.mem_cons.mpr (Or.inl rfl)),
        ih.mpr (fun u hu ↦ h u (List.mem_cons.mpr (Or.inr hu))), mul_one]

/-- Applying `reverseSymm M` to the product of a list of positive braids equals the product of the
reversed, entrywise-reversed list. -/
theorem reverseSymm_list_prod (M : CoxeterMatrix B) (s : List (ArtinMonoid M)) :
    reverseSymm M s.prod = (s.reverse.map (reverseSymm M)).prod := by
  induction s with
  | nil => simp
  | cons u s ih =>
    rw [List.prod_cons, reverseSymm_mul, ih, List.reverse_cons, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

private lemma map_reverseSymm_reverse_involutive (M : CoxeterMatrix B)
    (s : List (ArtinMonoid M)) :
    (s.reverse.map (reverseSymm M)).reverse.map (reverseSymm M) = s := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    simp only [List.reverse_cons, List.map_append, List.reverse_append, List.map_cons,
      List.map_nil, List.reverse_nil, List.nil_append, List.cons_append,
      reverseSymm_reverseSymm, ih]

end ListReversalHelpers

section GarsideNormalForms

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- A finite list `s : List (ArtinMonoid M)` is a *left Garside normal form* of `x : ArtinMonoid M`
with respect to `cs : CoxeterSystem M W` if `s.prod = x`, every entry of `s` is a non-identity
simple element, and `s[r] = maxSimpleLeftDiv cs (s.drop r).prod` for every `r < s.length`. -/
def IsLeftGarsideNormalForm (cs : CoxeterSystem M W) (x : ArtinMonoid M)
    (s : List (ArtinMonoid M)) : Prop := s.prod = x ∧ (∀ u ∈ s, u ∈ SimpleElements cs ∧ u ≠ 1) ∧
    ∀ r : ℕ, (hr : r < s.length) → s[r] = maxSimpleLeftDiv cs (s.drop r).prod

/-- Definitional characterization of `IsLeftGarsideNormalForm cs x s`. -/
@[simp, grind =] theorem isLeftGarsideNormalForm_iff (cs : CoxeterSystem M W) (x : ArtinMonoid M)
    (s : List (ArtinMonoid M)) :
    IsLeftGarsideNormalForm cs x s ↔
      s.prod = x ∧ (∀ u ∈ s, u ∈ SimpleElements cs ∧ u ≠ 1) ∧
        ∀ r : ℕ, (hr : r < s.length) → s[r] = maxSimpleLeftDiv cs (s.drop r).prod := Iff.rfl

/-- Equivalent tail characterization of `IsLeftGarsideNormalForm`: `s.prod = x`, every entry of `s`
is simple, the last entry of `s` is non-identity when `s ≠ []`, and
`s[r] = maxSimpleLeftDiv cs (s.drop r).prod` for all `r + 1 < s.length`. -/
theorem isLeftGarsideNormalForm_iff_tail (cs : CoxeterSystem M W) (x : ArtinMonoid M)
    (s : List (ArtinMonoid M)) :
    IsLeftGarsideNormalForm cs x s ↔
      s.prod = x ∧ (∀ u ∈ s, u ∈ SimpleElements cs) ∧
        (∀ hs : s ≠ [], s.getLast hs ≠ 1) ∧
        ∀ r : ℕ, (hr : r + 1 < s.length) →
          s[r]'(Nat.lt_of_succ_lt hr) = maxSimpleLeftDiv cs (s.drop r).prod := by
  refine ⟨fun h ↦ ⟨h.1, fun u hu ↦ (h.2.1 u hu).1,
      fun hs ↦ (h.2.1 _ (List.getLast_mem hs)).2,
      fun r hr ↦ h.2.2 r (Nat.lt_of_succ_lt hr)⟩,
    fun ⟨hprod, hmem, hlast, hstep⟩ ↦ ?_⟩
  have hall_eq : ∀ r : ℕ, (hr : r < s.length) → s[r] = maxSimpleLeftDiv cs (s.drop r).prod := by
    intro r hr
    by_cases hr1 : r + 1 < s.length
    · exact hstep r hr1
    · have hr_eq : r + 1 = s.length := by omega
      rw [drop_eq_singleton_of_succ_eq_length s r hr hr_eq, List.prod_cons, List.prod_nil, mul_one,
        maxSimpleLeftDiv_of_mem_simpleElements (hmem s[r] (List.getElem_mem hr))]
  refine ⟨hprod, fun u hu ↦ ⟨hmem u hu, ?_⟩, hall_eq⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hu
  intro h1
  have hs_ne : s ≠ [] := fun he ↦ by simp [he] at hr
  have hL1 : maxSimpleLeftDiv cs (s.drop r).prod = 1 := (hall_eq r hr).symm.trans h1
  have hdrop1 : (s.drop r).prod = 1 := (maxSimpleLeftDiv_eq_one_iff cs _).mp hL1
  exact hlast hs_ne (list_prod_eq_one_iff.mp hdrop1 _ (getLast_mem_drop s r hr hs_ne))

/-- The empty list `[]` is a left Garside normal form of `x` if and only if `x = 1`. -/
theorem isLeftGarsideNormalForm_nil_iff (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    IsLeftGarsideNormalForm cs x [] ↔ x = 1 := by
  rw [isLeftGarsideNormalForm_iff]
  exact ⟨fun h ↦ h.1.symm, fun hx ↦ ⟨hx.symm, by simp, fun _ hr ↦ by simp at hr⟩⟩

/-- Recursive characterization of `IsLeftGarsideNormalForm` on a nonempty list `u :: t`. -/
theorem isLeftGarsideNormalForm_cons_iff (cs : CoxeterSystem M W) (x u : ArtinMonoid M)
    (t : List (ArtinMonoid M)) :
    IsLeftGarsideNormalForm cs x (u :: t) ↔
      x ≠ 1 ∧ u = maxSimpleLeftDiv cs x ∧
        IsLeftGarsideNormalForm cs (maxSimpleLeftQuot cs x) t := by
  constructor
  · intro h
    have hu : u ∈ SimpleElements cs ∧ u ≠ 1 := h.2.1 u (List.mem_cons.mpr (Or.inl rfl))
    have hx_ne : x ≠ 1 := fun hx1 ↦ hu.2 <| (hasNoNontrivialUnit M).eq_one_left <| by
      simpa only [List.prod_cons, hx1] using h.1
    have hu_eq : u = maxSimpleLeftDiv cs x := by
      simpa only [List.getElem_cons_zero, List.drop_zero, h.1] using
        h.2.2 0 (Nat.zero_lt_succ t.length)
    have ht_prod : t.prod = maxSimpleLeftQuot cs x :=
      (mul_eq_iff_eq_maxSimpleLeftQuot cs x t.prod).mp
        (by simpa only [List.prod_cons, hu_eq] using h.1)
    refine ⟨hx_ne, hu_eq, ht_prod,
      fun v hv ↦ h.2.1 v (List.mem_cons.mpr (Or.inr hv)), fun r hr ↦ ?_⟩
    simpa only [List.getElem_cons_succ, List.drop_succ_cons] using
      h.2.2 (r + 1) (Nat.succ_lt_succ hr)
  · rintro ⟨hx_ne, rfl, ht⟩
    have hprod : (maxSimpleLeftDiv cs x :: t).prod = x := by
      rw [List.prod_cons, ht.1, maxSimpleLeftDiv_mul_maxSimpleLeftQuot]
    refine ⟨hprod, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hvt
      · exact ⟨maxSimpleLeftDiv_mem_simpleElements cs x,
          mt (maxSimpleLeftDiv_eq_one_iff cs x).mp hx_ne⟩
      · exact ht.2.1 v hvt
    · intro r hr
      cases r with
      | zero => simp only [List.getElem_cons_zero, List.drop_zero, hprod]
      | succ r =>
        simpa only [List.getElem_cons_succ, List.drop_succ_cons] using
          ht.2.2 r (Nat.lt_of_succ_lt_succ hr)

/-- A finite list `s : List (ArtinMonoid M)` is a *right Garside normal form* of `x` with respect
to `cs : CoxeterSystem M W` if `s.prod = x`, every entry of `s` is a non-identity simple element,
and `s[r] = maxSimpleRightDiv cs (s.take (r + 1)).prod` for every `r < s.length`. -/
def IsRightGarsideNormalForm (cs : CoxeterSystem M W) (x : ArtinMonoid M)
    (s : List (ArtinMonoid M)) : Prop := s.prod = x ∧ (∀ u ∈ s, u ∈ SimpleElements cs ∧ u ≠ 1) ∧
    ∀ r : ℕ, (hr : r < s.length) → s[r] = maxSimpleRightDiv cs (s.take (r + 1)).prod

/-- Definitional characterization of `IsRightGarsideNormalForm cs x s`. -/
@[simp, grind =] theorem isRightGarsideNormalForm_iff (cs : CoxeterSystem M W) (x : ArtinMonoid M)
    (s : List (ArtinMonoid M)) :
    IsRightGarsideNormalForm cs x s ↔
      s.prod = x ∧ (∀ u ∈ s, u ∈ SimpleElements cs ∧ u ≠ 1) ∧
        ∀ r : ℕ, (hr : r < s.length) → s[r] = maxSimpleRightDiv cs (s.take (r + 1)).prod := Iff.rfl

/-- Reversing a right Garside normal form of `x` and applying `reverseSymm M` entrywise yields a
left Garside normal form of `reverseSymm M x`. -/
theorem IsRightGarsideNormalForm.reverse {cs : CoxeterSystem M W} {x : ArtinMonoid M}
    {s : List (ArtinMonoid M)} (h : IsRightGarsideNormalForm cs x s) :
    IsLeftGarsideNormalForm cs (reverseSymm M x) (s.reverse.map (reverseSymm M)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← reverseSymm_list_prod, h.1]
  · intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    have hus : u ∈ s := List.mem_reverse.mp hu
    exact ⟨reverseSymm_mem_simpleElements_iff.mpr (h.2.1 u hus).1,
      fun h1 ↦ (h.2.1 u hus).2 (reverseSymm_injective M (h1.trans (reverseSymm_one M).symm))⟩
  · intro k hk
    have hk_len : k < s.length := by simpa using hk
    have hr : s.length - 1 - k < s.length := by omega
    have hsub : s.length - k = (s.length - 1 - k) + 1 := by omega
    rw [List.getElem_map, List.getElem_reverse, ← List.map_drop,
      List.drop_reverse, hsub, ← reverseSymm_list_prod, ← reverseSymm_maxSimpleRightDiv,
      ← h.2.2 (s.length - 1 - k) hr]

/-- Reversing a left Garside normal form of `x` and applying `reverseSymm M` entrywise yields a
right Garside normal form of `reverseSymm M x`. -/
theorem IsLeftGarsideNormalForm.reverse {cs : CoxeterSystem M W} {x : ArtinMonoid M}
    {s : List (ArtinMonoid M)} (h : IsLeftGarsideNormalForm cs x s) :
    IsRightGarsideNormalForm cs (reverseSymm M x) (s.reverse.map (reverseSymm M)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← reverseSymm_list_prod, h.1]
  · intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    have hus : u ∈ s := List.mem_reverse.mp hu
    exact ⟨reverseSymm_mem_simpleElements_iff.mpr (h.2.1 u hus).1,
      fun h1 ↦ (h.2.1 u hus).2 (reverseSymm_injective M (h1.trans (reverseSymm_one M).symm))⟩
  · intro k hk
    have hk_len : k < s.length := by simpa using hk
    have hr : s.length - 1 - k < s.length := by omega
    set r := s.length - 1 - k
    rw [List.getElem_map, List.getElem_reverse]
    set t := s.reverse.map (reverseSymm M) with ht_def
    have ht_len : t.length = s.length := by simp [ht_def]
    have hsub : t.length - r = k + 1 := by omega
    have hdrop : s.drop r = (t.take (k + 1)).reverse.map (reverseSymm M) := by
      have hs_eq : s = t.reverse.map (reverseSymm M) :=
        (map_reverseSymm_reverse_involutive M s).symm
      calc
        s.drop r = (t.reverse.map (reverseSymm M)).drop r := congrArg (·.drop r) hs_eq
        _ = (t.reverse.drop r).map (reverseSymm M) := List.map_drop.symm
        _ = (t.take (k + 1)).reverse.map (reverseSymm M) := by rw [List.drop_reverse, hsub]
    have hprod_take : (t.take (k + 1)).prod = reverseSymm M (s.drop r).prod := by
      rw [hdrop, ← reverseSymm_list_prod, reverseSymm_reverseSymm]
    rw [hprod_take, ← reverseSymm_maxSimpleLeftDiv, ← h.2.2 r hr]

/-- Word-reversal duality between right and left Garside normal forms. -/
theorem isRightGarsideNormalForm_iff_isLeftGarsideNormalForm_reverse (cs : CoxeterSystem M W)
    (x : ArtinMonoid M) (s : List (ArtinMonoid M)) :
    IsRightGarsideNormalForm cs x s ↔
      IsLeftGarsideNormalForm cs (reverseSymm M x) (s.reverse.map (reverseSymm M)) := by
  refine ⟨IsRightGarsideNormalForm.reverse, fun h ↦ ?_⟩
  simpa only [reverseSymm_reverseSymm, map_reverseSymm_reverse_involutive] using h.reverse

/-- Word-reversal duality between left and right Garside normal forms. -/
theorem isLeftGarsideNormalForm_iff_isRightGarsideNormalForm_reverse (cs : CoxeterSystem M W)
    (x : ArtinMonoid M) (s : List (ArtinMonoid M)) :
    IsLeftGarsideNormalForm cs x s ↔
      IsRightGarsideNormalForm cs (reverseSymm M x) (s.reverse.map (reverseSymm M)) := by
  refine ⟨IsLeftGarsideNormalForm.reverse, fun h ↦ ?_⟩
  simpa only [reverseSymm_reverseSymm, map_reverseSymm_reverse_involutive] using h.reverse

/-- Auxiliary structural recursion computing the greedy left Garside normal form in at most `n`
steps (`n ≥ wordLen M x`). -/
noncomputable def leftGarsideNormalFormAux (cs : CoxeterSystem M W) :
    ℕ → ArtinMonoid M → List (ArtinMonoid M)
  | 0, _ => []
  | n + 1, x => by
    classical
    exact if x = 1 then []
      else maxSimpleLeftDiv cs x :: leftGarsideNormalFormAux cs n (maxSimpleLeftQuot cs x)

private theorem leftGarsideNormalFormAux_eq_of_le (cs : CoxeterSystem M W) :
    ∀ (n m : ℕ) (x : ArtinMonoid M),
      wordLen M x ≤ n → wordLen M x ≤ m →
      leftGarsideNormalFormAux cs n x = leftGarsideNormalFormAux cs m x
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, x, hn, _ => by
    have hx1 : x = 1 := wordLen_eq_zero_iff.mp (Nat.le_zero.mp hn)
    simp only [leftGarsideNormalFormAux, hx1, ↓reduceIte]
  | _ + 1, 0, x, _, hm => by
    have hx1 : x = 1 := wordLen_eq_zero_iff.mp (Nat.le_zero.mp hm)
    simp only [leftGarsideNormalFormAux, hx1, ↓reduceIte]
  | n + 1, m + 1, x, hn, hm => by
    by_cases hx : x = 1
    · simp only [leftGarsideNormalFormAux, hx, ↓reduceIte]
    · simp only [leftGarsideNormalFormAux, hx, ↓reduceIte]
      have hlt := wordLen_maxSimpleLeftQuot_lt cs hx
      rw [leftGarsideNormalFormAux_eq_of_le cs n m (maxSimpleLeftQuot cs x)
        (by omega) (by omega)]

/-- The unique left Garside normal form $\mathcal{N}_L(x)$ of `x : ArtinMonoid M` with respect to
`cs : CoxeterSystem M W`. -/
noncomputable def leftGarsideNormalForm (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    List (ArtinMonoid M) := leftGarsideNormalFormAux cs (wordLen M x) x

/-- Definitional formula for `leftGarsideNormalForm cs x` via `leftGarsideNormalFormAux`. -/
theorem leftGarsideNormalForm_def (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    leftGarsideNormalForm cs x = leftGarsideNormalFormAux cs (wordLen M x) x := rfl

/-- The left Garside normal form of `1` is the empty list `[]`. -/
@[simp, grind =] theorem leftGarsideNormalForm_one (cs : CoxeterSystem M W) :
    leftGarsideNormalForm cs 1 = [] := rfl

/-- Recursive unfolding of `leftGarsideNormalForm` on any non-identity positive braid `x ≠ 1`. -/
theorem leftGarsideNormalForm_of_ne_one (cs : CoxeterSystem M W) {x : ArtinMonoid M} (hx : x ≠ 1) :
    leftGarsideNormalForm cs x =
      maxSimpleLeftDiv cs x :: leftGarsideNormalForm cs (maxSimpleLeftQuot cs x) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (mt wordLen_eq_zero_iff.mp hx)
  rw [leftGarsideNormalForm_def, hn]
  simp only [leftGarsideNormalFormAux, hx, ↓reduceIte]
  have hlt := wordLen_maxSimpleLeftQuot_lt cs hx
  rw [leftGarsideNormalForm_def, leftGarsideNormalFormAux_eq_of_le cs n
    (wordLen M (maxSimpleLeftQuot cs x)) (maxSimpleLeftQuot cs x) (by omega) le_rfl]

/-- Every non-identity simple element `x ∈ SimpleElements cs` has singleton left Garside normal
form `[x]`. -/
theorem leftGarsideNormalForm_of_mem_simpleElements {cs : CoxeterSystem M W} {x : ArtinMonoid M}
    (hx : x ∈ SimpleElements cs) (hne : x ≠ 1) :
    leftGarsideNormalForm cs x = [x] := by
  rw [leftGarsideNormalForm_of_ne_one cs hne, maxSimpleLeftDiv_of_mem_simpleElements hx,
    maxSimpleLeftQuot_of_mem_simpleElements hx, leftGarsideNormalForm_one]

/-- Every standard generator `gen M i` has singleton left Garside normal form `[gen M i]`. -/
@[simp, grind =] theorem leftGarsideNormalForm_gen (cs : CoxeterSystem M W) (i : B) :
    leftGarsideNormalForm cs (gen M i) = [gen M i] :=
  leftGarsideNormalForm_of_mem_simpleElements (gen_mem_simpleElements cs i) (gen_ne_one M i)

/-- `leftGarsideNormalForm cs x` is a left Garside normal form of `x`. -/
theorem isLeftGarsideNormalForm_leftGarsideNormalForm (cs : CoxeterSystem M W)
    (x : ArtinMonoid M) : IsLeftGarsideNormalForm cs x (leftGarsideNormalForm cs x) := by
  suffices hmain : ∀ n : ℕ, ∀ y : ArtinMonoid M,
      wordLen M y = n → IsLeftGarsideNormalForm cs y (leftGarsideNormalForm cs y) from
    hmain (wordLen M x) x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    intro y hy
    by_cases hy1 : y = 1
    · subst hy1; rw [leftGarsideNormalForm_one, isLeftGarsideNormalForm_nil_iff]
    · rw [leftGarsideNormalForm_of_ne_one cs hy1, isLeftGarsideNormalForm_cons_iff]
      exact ⟨hy1, rfl, ihn _ (hy ▸ wordLen_maxSimpleLeftQuot_lt cs hy1) _ rfl⟩

/-- The product of the left Garside normal form `leftGarsideNormalForm cs x` equals `x`. -/
@[simp, grind =] theorem prod_leftGarsideNormalForm (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    (leftGarsideNormalForm cs x).prod = x := (isLeftGarsideNormalForm_leftGarsideNormalForm cs x).1

/-- Uniqueness of left Garside normal forms: any list satisfying `IsLeftGarsideNormalForm cs x s`
coincides with `leftGarsideNormalForm cs x`. -/
theorem IsLeftGarsideNormalForm.eq_leftGarsideNormalForm {cs : CoxeterSystem M W}
    {x : ArtinMonoid M} {s : List (ArtinMonoid M)} (hs : IsLeftGarsideNormalForm cs x s) :
    s = leftGarsideNormalForm cs x := by
  induction s generalizing x with
  | nil =>
    rcases (isLeftGarsideNormalForm_nil_iff cs x).mp hs with rfl
    rw [leftGarsideNormalForm_one]
  | cons u t iht =>
    rcases (isLeftGarsideNormalForm_cons_iff cs x u t).mp hs with ⟨hx, rfl, ht⟩
    rw [leftGarsideNormalForm_of_ne_one cs hx, iht ht]

/-- `s` is a left Garside normal form of `x` if and only if `s = leftGarsideNormalForm cs x`. -/
theorem isLeftGarsideNormalForm_iff_eq_leftGarsideNormalForm (cs : CoxeterSystem M W)
    (x : ArtinMonoid M) (s : List (ArtinMonoid M)) :
    IsLeftGarsideNormalForm cs x s ↔ s = leftGarsideNormalForm cs x :=
  ⟨IsLeftGarsideNormalForm.eq_leftGarsideNormalForm,
    fun h ↦ h ▸ isLeftGarsideNormalForm_leftGarsideNormalForm cs x⟩

/-- Every element `x : ArtinMonoid M` admits a unique left Garside normal form. -/
theorem existsUnique_isLeftGarsideNormalForm (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    ∃! s : List (ArtinMonoid M), IsLeftGarsideNormalForm cs x s :=
  ⟨leftGarsideNormalForm cs x, isLeftGarsideNormalForm_leftGarsideNormalForm cs x,
    fun _ hs ↦ hs.eq_leftGarsideNormalForm⟩

/-- The unique right Garside normal form $\mathcal{N}_R(x)$ of `x : ArtinMonoid M` with respect to
`cs : CoxeterSystem M W`, obtained by reversing `leftGarsideNormalForm cs (reverseSymm M x)` and
applying `reverseSymm M` entrywise. -/
noncomputable def rightGarsideNormalForm (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    List (ArtinMonoid M) :=
  (leftGarsideNormalForm cs (reverseSymm M x)).reverse.map (reverseSymm M)

/-- Definitional formula for `rightGarsideNormalForm cs x` via word reversal of
`leftGarsideNormalForm`. -/
theorem rightGarsideNormalForm_def (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    rightGarsideNormalForm cs x =
      (leftGarsideNormalForm cs (reverseSymm M x)).reverse.map (reverseSymm M) := rfl

/-- The right Garside normal form of `1` is the empty list `[]`. -/
@[simp, grind =] theorem rightGarsideNormalForm_one (cs : CoxeterSystem M W) :
    rightGarsideNormalForm cs 1 = [] := rfl

/-- Every non-identity simple element `x ∈ SimpleElements cs` has singleton right Garside normal
form `[x]`. -/
theorem rightGarsideNormalForm_of_mem_simpleElements {cs : CoxeterSystem M W} {x : ArtinMonoid M}
    (hx : x ∈ SimpleElements cs) (hne : x ≠ 1) :
    rightGarsideNormalForm cs x = [x] := by
  have hrev_s : reverseSymm M x ∈ SimpleElements cs := reverseSymm_mem_simpleElements_iff.mpr hx
  have hrev_ne : reverseSymm M x ≠ 1 := fun h ↦
    hne (reverseSymm_injective M (h.trans (reverseSymm_one M).symm))
  rw [rightGarsideNormalForm_def, leftGarsideNormalForm_of_mem_simpleElements hrev_s hrev_ne]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
    reverseSymm_reverseSymm]

/-- Every standard generator `gen M i` has singleton right Garside normal form `[gen M i]`. -/
@[simp, grind =] theorem rightGarsideNormalForm_gen (cs : CoxeterSystem M W) (i : B) :
    rightGarsideNormalForm cs (gen M i) = [gen M i] :=
  rightGarsideNormalForm_of_mem_simpleElements (gen_mem_simpleElements cs i) (gen_ne_one M i)

/-- `rightGarsideNormalForm cs x` is a right Garside normal form of `x`. -/
theorem isRightGarsideNormalForm_rightGarsideNormalForm (cs : CoxeterSystem M W)
    (x : ArtinMonoid M) : IsRightGarsideNormalForm cs x (rightGarsideNormalForm cs x) := by
  rw [isRightGarsideNormalForm_iff_isLeftGarsideNormalForm_reverse, rightGarsideNormalForm_def,
    map_reverseSymm_reverse_involutive]
  exact isLeftGarsideNormalForm_leftGarsideNormalForm cs (reverseSymm M x)

/-- The product of the right Garside normal form `rightGarsideNormalForm cs x` equals `x`. -/
@[simp, grind =] theorem prod_rightGarsideNormalForm (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    (rightGarsideNormalForm cs x).prod = x :=
  (isRightGarsideNormalForm_rightGarsideNormalForm cs x).1

/-- Uniqueness of right Garside normal forms: any list satisfying `IsRightGarsideNormalForm cs x s`
coincides with `rightGarsideNormalForm cs x`. -/
theorem IsRightGarsideNormalForm.eq_rightGarsideNormalForm {cs : CoxeterSystem M W}
    {x : ArtinMonoid M} {s : List (ArtinMonoid M)} (hs : IsRightGarsideNormalForm cs x s) :
    s = rightGarsideNormalForm cs x := by
  have hL : s.reverse.map (reverseSymm M) = leftGarsideNormalForm cs (reverseSymm M x) :=
    ((isRightGarsideNormalForm_iff_isLeftGarsideNormalForm_reverse cs x s).mp
      hs).eq_leftGarsideNormalForm
  calc s = (s.reverse.map (reverseSymm M)).reverse.map (reverseSymm M) :=
        (map_reverseSymm_reverse_involutive M s).symm
    _ = rightGarsideNormalForm cs x := by rw [hL, rightGarsideNormalForm_def]

/-- `s` is a right Garside normal form of `x` if and only if `s = rightGarsideNormalForm cs x`. -/
theorem isRightGarsideNormalForm_iff_eq_rightGarsideNormalForm (cs : CoxeterSystem M W)
    (x : ArtinMonoid M) (s : List (ArtinMonoid M)) :
    IsRightGarsideNormalForm cs x s ↔ s = rightGarsideNormalForm cs x :=
  ⟨IsRightGarsideNormalForm.eq_rightGarsideNormalForm,
    fun h ↦ h ▸ isRightGarsideNormalForm_rightGarsideNormalForm cs x⟩

/-- Every element `x : ArtinMonoid M` admits a unique right Garside normal form. -/
theorem existsUnique_isRightGarsideNormalForm (cs : CoxeterSystem M W) (x : ArtinMonoid M) :
    ∃! s : List (ArtinMonoid M), IsRightGarsideNormalForm cs x s :=
  ⟨rightGarsideNormalForm cs x, isRightGarsideNormalForm_rightGarsideNormalForm cs x,
    fun _ hs ↦ hs.eq_rightGarsideNormalForm⟩

end GarsideNormalForms

section SquaredGeneratorNormalForm

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For every standard generator `gen M i`, its square `gen M i ^ 2` does not belong to
`SimpleElements cs`. -/
theorem gen_sq_notMem_simpleElements (cs : CoxeterSystem M W) (i : B) :
    gen M i ^ 2 ∉ SimpleElements cs := by
  rw [mem_simpleElements_iff_wordLen_eq, wordLen_pow, wordLen_gen, map_pow, toCoxeterGroup_gen,
    cs.simple_sq, CoxeterSystem.length_one]
  omega

/-- Michel's maximal simple left divisor of `gen M i ^ 2` is `gen M i`. -/
@[simp, grind =] theorem maxSimpleLeftDiv_gen_sq (cs : CoxeterSystem M W) (i : B) :
    maxSimpleLeftDiv cs (gen M i ^ 2) = gen M i := by
  have hdvd : Monoid.LeftDvd (gen M i) (maxSimpleLeftDiv cs (gen M i ^ 2)) :=
    (gen_leftDvd_iff_leftDvd_maxSimpleLeftDiv cs (gen M i ^ 2) i).mp ⟨gen M i, sq (gen M i)⟩
  rcases hdvd with ⟨u', hu'⟩
  set q := maxSimpleLeftQuot cs (gen M i ^ 2)
  have hmul : maxSimpleLeftDiv cs (gen M i ^ 2) * q = gen M i ^ 2 :=
    maxSimpleLeftDiv_mul_maxSimpleLeftQuot cs (gen M i ^ 2)
  have hq_ne : q ≠ 1 := fun hq1 ↦ gen_sq_notMem_simpleElements cs i <| by
    rw [hq1, mul_one] at hmul
    exact hmul ▸ maxSimpleLeftDiv_mem_simpleElements cs (gen M i ^ 2)
  have hq_pos : 0 < wordLen M q := Nat.pos_of_ne_zero (mt wordLen_eq_zero_iff.mp hq_ne)
  have hlen := congrArg (wordLen M) (hu' ▸ hmul)
  rw [wordLen_mul, wordLen_mul, wordLen_pow, wordLen_gen] at hlen
  have hu'0 : wordLen M u' = 0 := by omega
  rw [hu', wordLen_eq_zero_iff.mp hu'0, mul_one]

/-- Michel's maximal simple right divisor of `gen M i ^ 2` is `gen M i`. -/
@[simp, grind =] theorem maxSimpleRightDiv_gen_sq (cs : CoxeterSystem M W) (i : B) :
    maxSimpleRightDiv cs (gen M i ^ 2) = gen M i := by
  rw [maxSimpleRightDiv_def, reverseSymm_pow, reverseSymm_gen, maxSimpleLeftDiv_gen_sq,
    reverseSymm_gen]

/-- The left-divisor quotient of `gen M i ^ 2` is `gen M i`. -/
@[simp, grind =] theorem maxSimpleLeftQuot_gen_sq (cs : CoxeterSystem M W) (i : B) :
    maxSimpleLeftQuot cs (gen M i ^ 2) = gen M i :=
  ((mul_eq_iff_eq_maxSimpleLeftQuot cs (gen M i ^ 2) (gen M i)).mp
    (by rw [maxSimpleLeftDiv_gen_sq, ← sq])).symm

/-- The left Garside normal form of `gen M i ^ 2` is `[gen M i, gen M i]`. -/
@[simp, grind =] theorem leftGarsideNormalForm_gen_sq (cs : CoxeterSystem M W) (i : B) :
    leftGarsideNormalForm cs (gen M i ^ 2) = [gen M i, gen M i] := by
  have hne : gen M i ^ 2 ≠ 1 := fun h ↦ by have hlen := congrArg (wordLen M) h; simp at hlen
  rw [leftGarsideNormalForm_of_ne_one cs hne, maxSimpleLeftDiv_gen_sq, maxSimpleLeftQuot_gen_sq,
    leftGarsideNormalForm_gen]

/-- The right Garside normal form of `gen M i ^ 2` is `[gen M i, gen M i]`. -/
@[simp, grind =] theorem rightGarsideNormalForm_gen_sq (cs : CoxeterSystem M W) (i : B) :
    rightGarsideNormalForm cs (gen M i ^ 2) = [gen M i, gen M i] := by
  rw [rightGarsideNormalForm_def, reverseSymm_pow, reverseSymm_gen, leftGarsideNormalForm_gen_sq]
  simp

end SquaredGeneratorNormalForm

section RankTwoWitnesses

/-- Positive witness for `IsMaxSimpleLeftDiv` in `ArtinMonoid (CoxeterMatrix.A 2)`: $\sigma_0^+$ is
the maximal simple left divisor of $(\sigma_0^+)^2$. -/
theorem isMaxSimpleLeftDiv_gen_zero_sq_A2 : IsMaxSimpleLeftDiv (CoxeterMatrix.A 2).toCoxeterSystem
      (gen (CoxeterMatrix.A 2) 0 ^ 2) (gen (CoxeterMatrix.A 2) 0) := by
  rw [isMaxSimpleLeftDiv_iff_eq, maxSimpleLeftDiv_gen_sq]

/-- Positive witness for `IsMaxSimpleRightDiv` in `ArtinMonoid (CoxeterMatrix.A 2)`: $\sigma_0^+$
is the maximal simple right divisor of $(\sigma_0^+)^2$. -/
theorem isMaxSimpleRightDiv_gen_zero_sq_A2 :
    IsMaxSimpleRightDiv (CoxeterMatrix.A 2).toCoxeterSystem
      (gen (CoxeterMatrix.A 2) 0 ^ 2) (gen (CoxeterMatrix.A 2) 0) := by
  rw [isMaxSimpleRightDiv_iff_eq, maxSimpleRightDiv_gen_sq]

/-- Positive witness for `IsLeftGarsideNormalForm` in `ArtinMonoid (CoxeterMatrix.A 2)`:
`[gen (CoxeterMatrix.A 2) 0, gen (CoxeterMatrix.A 2) 0]` is the left Garside normal form of
`gen (CoxeterMatrix.A 2) 0 ^ 2`. -/
theorem isLeftGarsideNormalForm_gen_zero_sq_A2 :
    IsLeftGarsideNormalForm (CoxeterMatrix.A 2).toCoxeterSystem
      (gen (CoxeterMatrix.A 2) 0 ^ 2)
      [gen (CoxeterMatrix.A 2) 0, gen (CoxeterMatrix.A 2) 0] := by
  rw [isLeftGarsideNormalForm_iff_eq_leftGarsideNormalForm, leftGarsideNormalForm_gen_sq]

/-- Positive witness for `IsRightGarsideNormalForm` in `ArtinMonoid (CoxeterMatrix.A 2)`:
`[gen (CoxeterMatrix.A 2) 0, gen (CoxeterMatrix.A 2) 0]` is the right Garside normal form of
`gen (CoxeterMatrix.A 2) 0 ^ 2`. -/
theorem isRightGarsideNormalForm_gen_zero_sq_A2 :
    IsRightGarsideNormalForm (CoxeterMatrix.A 2).toCoxeterSystem
      (gen (CoxeterMatrix.A 2) 0 ^ 2)
      [gen (CoxeterMatrix.A 2) 0, gen (CoxeterMatrix.A 2) 0] := by
  rw [isRightGarsideNormalForm_iff_eq_rightGarsideNormalForm, rightGarsideNormalForm_gen_sq]

/-- In `ArtinMonoid (CoxeterMatrix.A 2)`, the length-two product $\sigma_0^+ \sigma_1^+$ belongs to
`SimpleElements (CoxeterMatrix.A 2).toCoxeterSystem`. -/
theorem gen_zero_mul_gen_one_mem_simpleElements_A2 :
    gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1 ∈
      SimpleElements (CoxeterMatrix.A 2).toCoxeterSystem :=
  mem_simpleElements_left_of_mul_mem gen_zero_one_zero_mem_simpleElements_A2

/-- Negative witness for `IsMaxSimpleLeftDiv` in `ArtinMonoid (CoxeterMatrix.A 2)`: $\sigma_0^+$ is
not the maximal simple left divisor of $\sigma_0^+ \sigma_1^+$. -/
theorem not_isMaxSimpleLeftDiv_gen_zero_one_A2 :
    ¬ IsMaxSimpleLeftDiv (CoxeterMatrix.A 2).toCoxeterSystem
      (gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1)
      (gen (CoxeterMatrix.A 2) 0) := by
  rw [isMaxSimpleLeftDiv_iff_eq,
    maxSimpleLeftDiv_of_mem_simpleElements gen_zero_mul_gen_one_mem_simpleElements_A2]
  intro h; have hlen := congrArg (wordLen (CoxeterMatrix.A 2)) h; simp at hlen

/-- Negative witness for `IsMaxSimpleRightDiv` in `ArtinMonoid (CoxeterMatrix.A 2)`: $\sigma_1^+$
is not the maximal simple right divisor of $\sigma_0^+ \sigma_1^+$. -/
theorem not_isMaxSimpleRightDiv_gen_zero_one_A2 :
    ¬ IsMaxSimpleRightDiv (CoxeterMatrix.A 2).toCoxeterSystem
      (gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1)
      (gen (CoxeterMatrix.A 2) 1) := by
  rw [isMaxSimpleRightDiv_iff_eq,
    maxSimpleRightDiv_of_mem_simpleElements gen_zero_mul_gen_one_mem_simpleElements_A2]
  intro h; have hlen := congrArg (wordLen (CoxeterMatrix.A 2)) h; simp at hlen

/-- The left Garside normal form of $\sigma_0^+ \sigma_1^+$ in `ArtinMonoid (CoxeterMatrix.A 2)` is
the singleton `[\sigma_0^+ \sigma_1^+]`. -/
theorem leftGarsideNormalForm_gen_zero_mul_gen_one_A2 :
    leftGarsideNormalForm (CoxeterMatrix.A 2).toCoxeterSystem
      (gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1) =
      [gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1] := by
  refine leftGarsideNormalForm_of_mem_simpleElements
    gen_zero_mul_gen_one_mem_simpleElements_A2 fun h ↦ ?_
  have hlen := congrArg (wordLen (CoxeterMatrix.A 2)) h
  simp at hlen

/-- The right Garside normal form of $\sigma_0^+ \sigma_1^+$ in `ArtinMonoid (CoxeterMatrix.A 2)`
is the singleton `[\sigma_0^+ \sigma_1^+]`. -/
theorem rightGarsideNormalForm_gen_zero_mul_gen_one_A2 :
    rightGarsideNormalForm (CoxeterMatrix.A 2).toCoxeterSystem
      (gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1) =
      [gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1] := by
  refine rightGarsideNormalForm_of_mem_simpleElements
    gen_zero_mul_gen_one_mem_simpleElements_A2 fun h ↦ ?_
  have hlen := congrArg (wordLen (CoxeterMatrix.A 2)) h
  simp at hlen

/-- Negative witness for `IsLeftGarsideNormalForm` in `ArtinMonoid (CoxeterMatrix.A 2)`: the pair
`[gen (CoxeterMatrix.A 2) 0, gen (CoxeterMatrix.A 2) 1]` of non-identity simple elements is not a
left Garside normal form of its product `gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1`. -/
theorem not_isLeftGarsideNormalForm_pair_gen_A2 :
    ¬ IsLeftGarsideNormalForm (CoxeterMatrix.A 2).toCoxeterSystem
      (gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1)
      [gen (CoxeterMatrix.A 2) 0, gen (CoxeterMatrix.A 2) 1] := by
  rw [isLeftGarsideNormalForm_iff_eq_leftGarsideNormalForm,
    leftGarsideNormalForm_gen_zero_mul_gen_one_A2]
  intro h; have hlen := congrArg List.length h; simp at hlen

/-- Negative witness for `IsRightGarsideNormalForm` in `ArtinMonoid (CoxeterMatrix.A 2)`: the pair
`[gen (CoxeterMatrix.A 2) 0, gen (CoxeterMatrix.A 2) 1]` of non-identity simple elements is not a
right Garside normal form of `gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1`. -/
theorem not_isRightGarsideNormalForm_pair_gen_A2 :
    ¬ IsRightGarsideNormalForm (CoxeterMatrix.A 2).toCoxeterSystem
      (gen (CoxeterMatrix.A 2) 0 * gen (CoxeterMatrix.A 2) 1)
      [gen (CoxeterMatrix.A 2) 0, gen (CoxeterMatrix.A 2) 1] := by
  rw [isRightGarsideNormalForm_iff_eq_rightGarsideNormalForm,
    rightGarsideNormalForm_gen_zero_mul_gen_one_A2]
  intro h; have hlen := congrArg List.length h; simp at hlen

end RankTwoWitnesses

end TauCeti.ArtinMonoid
