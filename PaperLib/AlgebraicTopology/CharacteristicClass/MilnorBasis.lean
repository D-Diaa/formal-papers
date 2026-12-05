module

public import PaperLib.AlgebraicTopology.CharacteristicClass.SteenrodSquare
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Tactic.IntervalCases

/-!
# The Milnor Basis of $\mathcal{A}(2)$ and $\mathcal{B}(2)$

This module formalizes the Milnor basis of `𝒜(2) = ⟨Sq¹, Sq², Sq⁴⟩` and `ℬ(2) = 𝒜(2)//E(Q₂)`,
homogeneous basis lists and Adams transition counts (`28, 66, 1, 24`), right `Q₂`-multiplication,
the split short exact sequence `0 ⟶ ℬ(2) ⟶ 𝒜(2) ⟶ ℬ(2) ⟶ 0`, left Milnor trinomial operators
`milnorSqA2` and `milnorSqB2`, their Adem relations via `ademCoeff`, and `Sqᵃ`-equivariance.

## Main declarations

- `AlgebraicTopology.MilnorBasisA2`, `AlgebraicTopology.MilnorBasisB2`,
  `AlgebraicTopology.bBasB2`, `AlgebraicTopology.bBas`, `AlgebraicTopology.qBas`,
  `AlgebraicTopology.aBas`: finite Milnor basis index types (`deg ≤ 23` and `deg ≤ 16`),
  homogeneous basis lists, and the four Adams transition counts (`28, 66, 1, 24`).
- `AlgebraicTopology.SteenrodA2`, `AlgebraicTopology.SteenrodB2`, `AlgebraicTopology.mulQ2`,
  `AlgebraicTopology.imQ2`, `AlgebraicTopology.projB2`, `AlgebraicTopology.embedB2`,
  `AlgebraicTopology.coeffQ2`, `AlgebraicTopology.iotaQ2`, `AlgebraicTopology.iotaQ2Equiv`,
  `AlgebraicTopology.quotImQ2EquivB2`, `AlgebraicTopology.splitA2Equiv`: `𝔽₂`-vector spaces, right
  `Q₂`-multiplication, short exact sequence, and linear splitting equivalences.
- `AlgebraicTopology.milnorSqA2`, `AlgebraicTopology.milnorSqB2`,
  `AlgebraicTopology.milnorSqA2_comp_eq_sum_ademCoeff`,
  `AlgebraicTopology.milnorSqB2_comp_eq_sum_ademCoeff`,
  `AlgebraicTopology.projB2_comp_milnorSqA2`, `AlgebraicTopology.milnorSqA2_comp_iotaQ2`,
  `AlgebraicTopology.milnorSqA2_comp_mulQ2`: left Milnor `Sqᵃ` operators, Adem relations, and
  `Q₂`-splitting equivariance.
-/

@[expose] public section

namespace AlgebraicTopology
/-! ### Milnor basis index sets, gradings, and homogeneous basis enumerations -/

/-- Milnor basis index set `Fin 8 × Fin 4 × Fin 2` of `𝒜(2)`. -/
abbrev MilnorBasisA2 : Type := Fin 8 × Fin 4 × Fin 2

/-- Milnor basis index set `Fin 8 × Fin 4` of `ℬ(2) = 𝒜(2)//E(Q₂)`. -/
abbrev MilnorBasisB2 : Type := Fin 8 × Fin 4

/-- Topological degree `r₁ + 3 r₂ + 7 r₃` of `(r₁, r₂, r₃) : MilnorBasisA2`. -/
def MilnorBasisA2.deg : MilnorBasisA2 → ℕ := fun (r1, r2, r3) ↦ r1.val + 3 * r2.val + 7 * r3.val

/-- Evaluation of `MilnorBasisA2.deg` on a triple `(r1, r2, r3)`. -/
@[simp, grind =] theorem MilnorBasisA2.deg_mk (r1 : Fin 8) (r2 : Fin 4) (r3 : Fin 2) :
    MilnorBasisA2.deg (r1, r2, r3) = r1.val + 3 * r2.val + 7 * r3.val := rfl

/-- Every `r : MilnorBasisA2` satisfies `r.deg ≤ 23`. -/
theorem MilnorBasisA2.deg_le_twenty_three (r : MilnorBasisA2) : r.deg ≤ 23 := by
  rcases r with ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩, ⟨r3, hr3⟩⟩; simp only [deg_mk]; omega

/-- Unit Milnor basis element `(0, 0, 0) : MilnorBasisA2` of degree `0`. -/
def MilnorBasisA2.unit : MilnorBasisA2 := (0, 0, 0)

/-- Definitional unfolding of `MilnorBasisA2.unit`. -/
theorem MilnorBasisA2.unit_def : MilnorBasisA2.unit = (0, 0, 0) := rfl

/-- Exterior primitive `Q₂ = (0, 0, 1) : MilnorBasisA2` of degree `7`. -/
def MilnorBasisA2.q2 : MilnorBasisA2 := (0, 0, 1)

/-- Definitional unfolding of `MilnorBasisA2.q2`. -/
theorem MilnorBasisA2.q2_def : MilnorBasisA2.q2 = (0, 0, 1) := rfl

/-- Top socle Milnor basis element `(7, 3, 1) : MilnorBasisA2` of degree `23`. -/
def MilnorBasisA2.top : MilnorBasisA2 := (7, 3, 1)

/-- Definitional unfolding of `MilnorBasisA2.top`. -/
theorem MilnorBasisA2.top_def : MilnorBasisA2.top = (7, 3, 1) := rfl

/-- The unit basis element `MilnorBasisA2.unit` has degree `0`. -/
@[simp, grind =] theorem MilnorBasisA2.deg_unit : MilnorBasisA2.unit.deg = 0 := rfl

/-- The exterior primitive `MilnorBasisA2.q2` has degree `7`. -/
@[simp, grind =] theorem MilnorBasisA2.deg_q2 : MilnorBasisA2.q2.deg = 7 := rfl

/-- The top socle element `MilnorBasisA2.top` has degree `23`. -/
@[simp, grind =] theorem MilnorBasisA2.deg_top : MilnorBasisA2.top.deg = 23 := rfl

/-- Topological degree `s₁ + 3 s₂` of `(s₁, s₂) : MilnorBasisB2`. -/
def MilnorBasisB2.deg : MilnorBasisB2 → ℕ := fun (r1, r2) ↦ r1.val + 3 * r2.val

/-- Evaluation of `MilnorBasisB2.deg` on a pair `(r1, r2)`. -/
@[simp, grind =] theorem MilnorBasisB2.deg_mk (r1 : Fin 8) (r2 : Fin 4) :
    MilnorBasisB2.deg (r1, r2) = r1.val + 3 * r2.val := rfl

/-- Every `s : MilnorBasisB2` satisfies `s.deg ≤ 16`. -/
theorem MilnorBasisB2.deg_le_sixteen (s : MilnorBasisB2) : s.deg ≤ 16 := by
  rcases s with ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩; simp only [deg_mk]; omega

/-- Unit Milnor basis element `(0, 0) : MilnorBasisB2` of degree `0`. -/
def MilnorBasisB2.unit : MilnorBasisB2 := (0, 0)

/-- Definitional unfolding of `MilnorBasisB2.unit`. -/
theorem MilnorBasisB2.unit_def : MilnorBasisB2.unit = (0, 0) := rfl

/-- Top socle Milnor basis element `(7, 3) : MilnorBasisB2` of degree `16`. -/
def MilnorBasisB2.top : MilnorBasisB2 := (7, 3)

/-- Definitional unfolding of `MilnorBasisB2.top`. -/
theorem MilnorBasisB2.top_def : MilnorBasisB2.top = (7, 3) := rfl

/-- The unit basis element `MilnorBasisB2.unit` has degree `0`. -/
@[simp, grind =] theorem MilnorBasisB2.deg_unit : MilnorBasisB2.unit.deg = 0 := rfl

/-- The top socle element `MilnorBasisB2.top` has degree `16`. -/
@[simp, grind =] theorem MilnorBasisB2.deg_top : MilnorBasisB2.top.deg = 16 := rfl

/-- Embedding `MilnorBasisB2 → MilnorBasisA2` setting `r₃ = 0`. -/
def MilnorBasisB2.toA2Zero (s : MilnorBasisB2) : MilnorBasisA2 := (s.1, s.2, 0)

/-- Evaluation of `MilnorBasisB2.toA2Zero` on a pair `(r1, r2)`. -/
@[simp, grind =] theorem MilnorBasisB2.toA2Zero_mk (r1 : Fin 8) (r2 : Fin 4) :
    MilnorBasisB2.toA2Zero (r1, r2) = (r1, r2, 0) := rfl

/-- Embedding into `MilnorBasisA2` with `r₃ = 0` preserves topological degree. -/
@[simp, grind =] theorem MilnorBasisB2.deg_toA2Zero (s : MilnorBasisB2) :
    s.toA2Zero.deg = s.deg := by cases s; simp

/-- Embedding `MilnorBasisB2 → MilnorBasisA2` setting `r₃ = 1`. -/
def MilnorBasisB2.toA2One (s : MilnorBasisB2) : MilnorBasisA2 := (s.1, s.2, 1)

/-- Evaluation of `MilnorBasisB2.toA2One` on a pair `(r1, r2)`. -/
@[simp, grind =] theorem MilnorBasisB2.toA2One_mk (r1 : Fin 8) (r2 : Fin 4) :
    MilnorBasisB2.toA2One (r1, r2) = (r1, r2, 1) := rfl

/-- Embedding into `MilnorBasisA2` with `r₃ = 1` shifts topological degree by `7`. -/
@[simp, grind =] theorem MilnorBasisB2.deg_toA2One (s : MilnorBasisB2) :
    s.toA2One.deg = s.deg + 7 := by cases s; simp

/-- Projection `MilnorBasisA2 → MilnorBasisB2` forgetting `r₃`. -/
def MilnorBasisA2.toB2 : MilnorBasisA2 → MilnorBasisB2 := fun (r1, r2, _) ↦ (r1, r2)

/-- Evaluation of `MilnorBasisA2.toB2` on a triple `(r1, r2, r3)`. -/
@[simp, grind =] theorem MilnorBasisA2.toB2_mk (r1 : Fin 8) (r2 : Fin 4) (r3 : Fin 2) :
    MilnorBasisA2.toB2 (r1, r2, r3) = (r1, r2) := rfl

/-- Projecting `s.toA2Zero` back to `MilnorBasisB2` recovers `s`. -/
@[simp, grind =] theorem MilnorBasisB2.toB2_toA2Zero (s : MilnorBasisB2) :
    s.toA2Zero.toB2 = s := rfl

/-- Projecting `s.toA2One` back to `MilnorBasisB2` recovers `s`. -/
@[simp, grind =] theorem MilnorBasisB2.toB2_toA2One (s : MilnorBasisB2) : s.toA2One.toB2 = s := rfl

/-- Ordered list of degree-`n` Milnor basis pairs in `MilnorBasisB2`. -/
def bBasB2 (n : ℕ) : List MilnorBasisB2 :=
  (List.finRange 4).filterMap fun j ↦
    if 3 * j.1 ≤ n then
      if h2 : n - 3 * j.1 < 8 then some (⟨n - 3 * j.1, h2⟩, j) else none
    else none

/-- Ordered list of degree-`n` Milnor basis triples in `MilnorBasisA2` with `r₃ = 0`. -/
def bBas (n : ℕ) : List MilnorBasisA2 := (bBasB2 n).map MilnorBasisB2.toA2Zero

/-- Ordered list of degree-`n` Milnor basis triples in `MilnorBasisA2` with `r₃ = 1`. -/
def qBas (n : ℕ) : List MilnorBasisA2 :=
  if 7 ≤ n then (bBasB2 (n - 7)).map MilnorBasisB2.toA2One else []

/-- Ordered list of all degree-`n` Milnor basis triples in `MilnorBasisA2`. -/
def aBas (n : ℕ) : List MilnorBasisA2 := bBas n ++ qBas n

/-- Membership criterion for `bBasB2 n`: `s ∈ bBasB2 n ↔ s.deg = n`. -/
@[simp, grind =] theorem mem_bBasB2_iff (n : ℕ) (s : MilnorBasisB2) : s ∈ bBasB2 n ↔ s.deg = n := by
  rcases s with ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩
  simp only [bBasB2, List.mem_filterMap, List.mem_finRange, true_and, MilnorBasisB2.deg_mk]
  refine ⟨fun ⟨j, h⟩ ↦ ?_, fun hdeg ↦ ⟨⟨r2, hr2⟩, ?_⟩⟩
  · split_ifs at h with h1 h2
    obtain ⟨h_r1, h_r2⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [Fin.ext_iff] at h_r1 h_r2; omega
  · simp only [(by omega : 3 * r2 ≤ n), ↓reduceIte, (by omega : n - 3 * r2 < 8), ↓reduceDIte,
      Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, and_true]
    omega

/-- Membership criterion for `bBas n`: degree `n` with `r₃ = 0`. -/
@[simp, grind =] theorem mem_bBas_iff (n : ℕ) (r : MilnorBasisA2) :
    r ∈ bBas n ↔ r.deg = n ∧ r.snd.snd = 0 := by
  rcases r with ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩, ⟨r3, hr3⟩⟩
  simp only [bBas, List.mem_map, mem_bBasB2_iff, Prod.exists, MilnorBasisB2.toA2Zero_mk,
    MilnorBasisA2.deg_mk, MilnorBasisB2.deg_mk, Prod.ext_iff, Fin.ext_iff, Fin.val_zero,
    Fin.exists_iff]
  exact ⟨by rintro ⟨_, _, _, _, _, rfl, rfl, rfl⟩; omega,
    fun ⟨_, rfl⟩ ↦ ⟨r1, hr1, r2, hr2, by omega, rfl, rfl, rfl⟩⟩

/-- Membership criterion for `qBas n`: degree `n` with `r₃ = 1`. -/
@[simp, grind =] theorem mem_qBas_iff (n : ℕ) (r : MilnorBasisA2) :
    r ∈ qBas n ↔ r.deg = n ∧ r.snd.snd = 1 := by
  rcases r with ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩, ⟨r3, hr3⟩⟩
  rw [qBas]; split_ifs with hn
  · simp only [List.mem_map, mem_bBasB2_iff, Prod.exists, MilnorBasisB2.toA2One_mk,
      MilnorBasisA2.deg_mk, MilnorBasisB2.deg_mk, Prod.ext_iff, Fin.ext_iff, Fin.val_one,
      Fin.exists_iff]
    exact ⟨by rintro ⟨_, _, _, _, _, rfl, rfl, rfl⟩; omega,
      fun ⟨_, rfl⟩ ↦ ⟨r1, hr1, r2, hr2, by omega, rfl, rfl, rfl⟩⟩
  · simp only [List.not_mem_nil, MilnorBasisA2.deg_mk, Fin.ext_iff, Fin.val_one, false_iff]; omega

/-- Membership criterion for `aBas n`: `r ∈ aBas n ↔ r.deg = n`. -/
@[simp, grind =] theorem mem_aBas_iff (n : ℕ) (r : MilnorBasisA2) : r ∈ aBas n ↔ r.deg = n := by
  rcases r with ⟨_, _, ⟨_, _⟩⟩
  simp only [aBas, List.mem_append, mem_bBas_iff, mem_qBas_iff, Fin.ext_iff, Fin.val_zero,
    Fin.val_one]; omega

/-- Adams transition block entry count `∑ n ∈ Finset.range 9, |B_n| * |B_{n+8}| = 28`. -/
theorem sum_bBas_mul_bBas_add_eight :
    (∑ n ∈ Finset.range 9, (bBas n).length * (bBas (n + 8)).length) = 28 := by decide

/-- Adams transition block entry count `∑ n ∈ Finset.range 16, |B_n| * |B_{n+1}| = 66`. -/
theorem sum_bBas_mul_bBas_add_one :
    (∑ n ∈ Finset.range 16, (bBas n).length * (bBas (n + 1)).length) = 66 := by decide

/-- Adams transition block entry count `|B_0| * |B_{16}| = 1`. -/
theorem bBas_zero_mul_bBas_sixteen : (bBas 0).length * (bBas 16).length = 1 := by decide

/-- Adams transition block entry count `∑ n ∈ Finset.range 8, |B_n| * |B_{n+9}| = 24`. -/
theorem sum_bBas_mul_bBas_add_nine :
    (∑ n ∈ Finset.range 8, (bBas n).length * (bBas (n + 9)).length) = 24 := by decide

/-! ### `𝒜(2)`, `ℬ(2)`, right `Q₂`-multiplication, short exact sequence, and linear splitting -/

/-- Underlying `(ZMod 2)`-vector space `MilnorBasisA2 → ZMod 2` of `𝒜(2)`. -/
abbrev SteenrodA2 : Type := MilnorBasisA2 → ZMod 2

/-- Underlying `(ZMod 2)`-vector space `MilnorBasisB2 → ZMod 2` of `ℬ(2)`. -/
abbrev SteenrodB2 : Type := MilnorBasisB2 → ZMod 2

/-- Kronecker delta basis vector `e_r : I → ZMod 2`. -/
def basisVec {I : Type} [DecidableEq I] (r : I) : I → ZMod 2 := fun s ↦ if s = r then 1 else 0

/-- Definitional unfolding of `basisVec`. -/
theorem basisVec_def {I : Type} [DecidableEq I] (r : I) :
    basisVec r = fun s ↦ if s = r then 1 else 0 := rfl

/-- Coordinatewise evaluation of `basisVec r`. -/
@[simp, grind =] theorem basisVec_apply {I : Type} [DecidableEq I] (r s : I) :
    basisVec r s = if s = r then 1 else 0 := rfl

/-- Standard Milnor basis vector `Sq(r₁, r₂, r₃) : SteenrodA2`. -/
abbrev basisA2 : MilnorBasisA2 → SteenrodA2 := basisVec

/-- Standard Milnor basis vector `Sq(s₁, s₂) : SteenrodB2`. -/
abbrev basisB2 : MilnorBasisB2 → SteenrodB2 := basisVec

/-- Expansion of any vector `x : I → ZMod 2` in the standard basis `basisVec`. -/
@[simp] theorem sum_smul_basisVec {I : Type} [Fintype I] [DecidableEq I] (x : I → ZMod 2) :
    (∑ r : I, x r • basisVec r) = x := by ext s; simp [Finset.sum_apply, basisVec_apply]

private lemma linearMap_ext_basisVec {I : Type} [Fintype I] [DecidableEq I] {M : Type*}
    [AddCommMonoid M] [Module (ZMod 2) M] {f g : (I → ZMod 2) →ₗ[ZMod 2] M}
    (h : ∀ r ∈ (Finset.univ : Finset I), f (basisVec r) = g (basisVec r)) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  rw [← sum_smul_basisVec x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun r hr ↦ by rw [map_smul, map_smul, h r hr]

/-- Right multiplication `x ↦ x · Q₂` on `SteenrodA2`. -/
def mulQ2 : SteenrodA2 →ₗ[ZMod 2] SteenrodA2 where
  toFun x r := if r.snd.snd = 1 then x r.toB2.toA2Zero else 0
  map_add' _ _ := by ext; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by ext; simp [mul_ite]

/-- Definitional unfolding of `mulQ2`. -/
theorem mulQ2_def :
    (mulQ2 : SteenrodA2 → SteenrodA2) =
      fun x r ↦ if r.snd.snd = 1 then x r.toB2.toA2Zero else 0 := rfl

/-- Coordinatewise evaluation of `mulQ2`. -/
@[simp, grind =] theorem mulQ2_apply (x : SteenrodA2) (r : MilnorBasisA2) :
    mulQ2 x r = if r.snd.snd = 1 then x r.toB2.toA2Zero else 0 := rfl

/-- Exterior nilpotence `mulQ2 ∘ₗ mulQ2 = 0`. -/
@[simp, grind =] theorem mulQ2_comp_mulQ2 : mulQ2 ∘ₗ mulQ2 = 0 :=
  LinearMap.ext fun _ ↦ funext fun ⟨_, _, _⟩ ↦ by simp [mulQ2_apply]

/-- Pointwise exterior nilpotence `mulQ2 (mulQ2 x) = 0`. -/
@[simp, grind =] theorem mulQ2_mulQ2 (x : SteenrodA2) : mulQ2 (mulQ2 x) = 0 :=
  DFunLike.congr_fun mulQ2_comp_mulQ2 x

/-- Image submodule `im(· Q₂) = LinearMap.range mulQ2` in `SteenrodA2`. -/
def imQ2 : Submodule (ZMod 2) SteenrodA2 := LinearMap.range mulQ2

/-- Definitional unfolding of `imQ2`. -/
theorem imQ2_def : imQ2 = LinearMap.range mulQ2 := rfl

/-- Membership criterion for `imQ2`: all `r₃ = 0` coordinates vanish. -/
@[simp, grind =] theorem mem_imQ2_iff (x : SteenrodA2) :
    x ∈ imQ2 ↔ ∀ (r1 : Fin 8) (r2 : Fin 4), x (r1, r2, 0) = 0 := by
  simp only [imQ2, LinearMap.mem_range]
  refine ⟨by rintro ⟨y, rfl⟩ r1 r2; simp [mulQ2_apply],
    fun h ↦ ⟨fun ⟨r1, r2, r3⟩ ↦ if r3 = 0 then x (r1, r2, 1) else 0, ?_⟩⟩
  ext ⟨r1, r2, r3⟩
  fin_cases r3
  · simp [mulQ2_apply, h r1 r2]
  · rfl

/-- Exactness of `(· Q₂)` on `𝒜(2)`: `LinearMap.ker mulQ2 = imQ2`. -/
theorem ker_mulQ2_eq_imQ2 : LinearMap.ker mulQ2 = imQ2 := by
  ext x; simp only [LinearMap.mem_ker, mem_imQ2_iff]
  refine ⟨fun hx r1 r2 ↦ by simpa [mulQ2_apply] using congrFun hx (r1, r2, 1), fun hx ↦ ?_⟩
  ext ⟨r1, r2, r3⟩
  fin_cases r3
  · simp [mulQ2_apply]
  · simpa [mulQ2_apply] using hx r1 r2

/-- Quotient projection `π_{ℬ(2)} : SteenrodA2 →ₗ[ZMod 2] SteenrodB2` restricting to `r₃ = 0`. -/
def projB2 : SteenrodA2 →ₗ[ZMod 2] SteenrodB2 :=
  ⟨⟨fun x s ↦ x (s.1, s.2, 0), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Definitional unfolding of `projB2`. -/
theorem projB2_def : (projB2 : SteenrodA2 → SteenrodB2) = fun x s ↦ x (s.1, s.2, 0) := rfl

/-- Coordinatewise evaluation of `projB2`. -/
@[simp, grind =] theorem projB2_apply (x : SteenrodA2) (s : MilnorBasisB2) :
    projB2 x s = x (s.1, s.2, 0) := rfl

/-- Linear section `η_{ℬ(2)} : SteenrodB2 →ₗ[ZMod 2] SteenrodA2` onto `r₃ = 0`. -/
def embedB2 : SteenrodB2 →ₗ[ZMod 2] SteenrodA2 where
  toFun y r := if r.snd.snd = 0 then y r.toB2 else 0; map_smul' _ _ := by ext; simp [mul_ite]
  map_add' _ _ := by ext; simp only [Pi.add_apply]; split_ifs <;> ring

/-- Definitional unfolding of `embedB2`. -/
theorem embedB2_def :
    (embedB2 : SteenrodB2 → SteenrodA2) = fun y r ↦ if r.snd.snd = 0 then y r.toB2 else 0 := rfl

/-- Coordinatewise evaluation of `embedB2`. -/
@[simp, grind =] theorem embedB2_apply (y : SteenrodB2) (r : MilnorBasisA2) :
    embedB2 y r = if r.snd.snd = 0 then y r.toB2 else 0 := rfl

/-- `Q₂`-coefficient map `c_{Q₂} : SteenrodA2 →ₗ[ZMod 2] SteenrodB2` extracting `r₃ = 1`. -/
def coeffQ2 : SteenrodA2 →ₗ[ZMod 2] SteenrodB2 :=
  ⟨⟨fun x s ↦ x (s.1, s.2, 1), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Definitional unfolding of `coeffQ2`. -/
theorem coeffQ2_def : (coeffQ2 : SteenrodA2 → SteenrodB2) = fun x s ↦ x (s.1, s.2, 1) := rfl

/-- Coordinatewise evaluation of `coeffQ2`. -/
@[simp, grind =] theorem coeffQ2_apply (x : SteenrodA2) (s : MilnorBasisB2) :
    coeffQ2 x s = x (s.1, s.2, 1) := rfl

/-- `Q₂`-inclusion `ι_{Q₂} : SteenrodB2 →ₗ[ZMod 2] SteenrodA2` onto `r₃ = 1`. -/
def iotaQ2 : SteenrodB2 →ₗ[ZMod 2] SteenrodA2 where
  toFun y r := if r.snd.snd = 1 then y r.toB2 else 0; map_smul' _ _ := by ext; simp [mul_ite]
  map_add' _ _ := by ext; simp only [Pi.add_apply]; split_ifs <;> ring

/-- Definitional unfolding of `iotaQ2`. -/
theorem iotaQ2_def :
    (iotaQ2 : SteenrodB2 → SteenrodA2) = fun y r ↦ if r.snd.snd = 1 then y r.toB2 else 0 := rfl

/-- Coordinatewise evaluation of `iotaQ2`. -/
@[simp, grind =] theorem iotaQ2_apply (y : SteenrodB2) (r : MilnorBasisA2) :
    iotaQ2 y r = if r.snd.snd = 1 then y r.toB2 else 0 := rfl

/-- `embedB2` is a right inverse of `projB2`. -/
@[simp] theorem projB2_embedB2 (y : SteenrodB2) : projB2 (embedB2 y) = y := by ext ⟨_, _⟩; rfl

/-- `coeffQ2` is a left inverse of `iotaQ2`. -/
@[simp] theorem coeffQ2_iotaQ2 (y : SteenrodB2) : coeffQ2 (iotaQ2 y) = y := by ext ⟨_, _⟩; rfl

/-- Composition `projB2 ∘ iotaQ2` vanishes identically. -/
@[simp] theorem projB2_iotaQ2 (y : SteenrodB2) : projB2 (iotaQ2 y) = 0 := by ext ⟨_, _⟩; rfl

/-- Composition `coeffQ2 ∘ embedB2` vanishes identically. -/
@[simp] theorem coeffQ2_embedB2 (y : SteenrodB2) : coeffQ2 (embedB2 y) = 0 := by ext ⟨_, _⟩; rfl

/-- Factorization `iotaQ2 (projB2 x) = mulQ2 x`. -/
@[simp] theorem iotaQ2_projB2 (x : SteenrodA2) : iotaQ2 (projB2 x) = mulQ2 x := rfl

/-- Right `Q₂`-multiplication on `embedB2 y` yields `iotaQ2 y`. -/
@[simp] theorem mulQ2_embedB2 (y : SteenrodB2) : mulQ2 (embedB2 y) = iotaQ2 y := by
  ext ⟨_, _, r3⟩; fin_cases r3 <;> rfl

/-- Right `Q₂`-multiplication annihilates the image of `iotaQ2`. -/
@[simp] theorem mulQ2_iotaQ2 (y : SteenrodB2) : mulQ2 (iotaQ2 y) = 0 := by
  rw [← iotaQ2_projB2, projB2_iotaQ2, map_zero]

/-- Direct-sum decomposition `embedB2 (projB2 x) + iotaQ2 (coeffQ2 x) = x` in `SteenrodA2`. -/
@[simp] theorem embedB2_projB2_add_iotaQ2_coeffQ2 (x : SteenrodA2) :
    embedB2 (projB2 x) + iotaQ2 (coeffQ2 x) = x := by
  ext ⟨_, _, r3⟩; fin_cases r3 <;> simp

/-- `projB2` is surjective. -/
theorem surjective_projB2 : Function.Surjective projB2 := fun y ↦ ⟨embedB2 y, projB2_embedB2 y⟩

/-- `iotaQ2` is injective. -/
theorem injective_iotaQ2 : Function.Injective iotaQ2 :=
  Function.LeftInverse.injective coeffQ2_iotaQ2

/-- The range of `iotaQ2` coincides with `imQ2`. -/
@[simp] theorem range_iotaQ2_eq_imQ2 : LinearMap.range iotaQ2 = imQ2 := by
  have h : mulQ2 ∘ₗ embedB2 = iotaQ2 := LinearMap.ext mulQ2_embedB2
  rw [← h]; ext x; simp only [LinearMap.mem_range, LinearMap.comp_apply, imQ2]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨embedB2 y, hy⟩, fun ⟨z, hz⟩ ↦ ⟨projB2 z, hz⟩⟩

/-- `LinearMap.ker projB2 = imQ2`. -/
@[simp] theorem ker_projB2_eq_imQ2 : LinearMap.ker projB2 = imQ2 := by
  ext x; simp [LinearMap.mem_ker, mem_imQ2_iff, funext_iff, Prod.forall, projB2_apply]

/-- Exactness of `imQ2 ↪ SteenrodA2 → projB2 → SteenrodB2`. -/
theorem exact_imQ2_subtype_projB2 : Function.Exact imQ2.subtype projB2 := by
  rw [LinearMap.exact_iff, ker_projB2_eq_imQ2, Submodule.range_subtype]

/-- Exactness of `SteenrodB2 → iotaQ2 → SteenrodA2 → projB2 → SteenrodB2`. -/
theorem exact_iotaQ2_projB2 : Function.Exact iotaQ2 projB2 := by
  rw [LinearMap.exact_iff, ker_projB2_eq_imQ2, range_iotaQ2_eq_imQ2]

/-- `(ZMod 2)`-linear isomorphism `SteenrodB2 ≃ₗ[ZMod 2] imQ2` induced by `iotaQ2`. -/
def iotaQ2Equiv : SteenrodB2 ≃ₗ[ZMod 2] imQ2 where
  toFun y := ⟨iotaQ2 y, by rw [← range_iotaQ2_eq_imQ2]; exact ⟨y, rfl⟩⟩
  map_add' x y := Subtype.ext (map_add iotaQ2 x y); map_smul' c x := Subtype.ext (map_smul _ c x)
  invFun z := coeffQ2 z.1; left_inv := coeffQ2_iotaQ2
  right_inv z := by
    ext ⟨r1, r2, r3⟩; fin_cases r3
    · simp [iotaQ2_apply, (mem_imQ2_iff z.1).mp z.2 r1 r2]
    · rfl

/-- Underlying `SteenrodA2` vector of `iotaQ2Equiv y` is `iotaQ2 y`. -/
@[simp, grind =] theorem iotaQ2Equiv_coe_apply (y : SteenrodB2) :
    (iotaQ2Equiv y : SteenrodA2) = iotaQ2 y := rfl

/-- Evaluation of `iotaQ2Equiv.symm` extracts the `Q₂`-coefficient via `coeffQ2`. -/
@[simp, grind =] theorem iotaQ2Equiv_symm_apply (z : imQ2) : iotaQ2Equiv.symm z = coeffQ2 z.1 := rfl

/-- `(ZMod 2)`-linear isomorphism `(SteenrodA2 ⧸ imQ2) ≃ₗ[ZMod 2] SteenrodB2` via `projB2`. -/
def quotImQ2EquivB2 : (SteenrodA2 ⧸ imQ2) ≃ₗ[ZMod 2] SteenrodB2 where
  toLinearMap := imQ2.liftQ projB2 (le_of_eq ker_projB2_eq_imQ2.symm)
  invFun y := Submodule.Quotient.mk (embedB2 y); right_inv := projB2_embedB2
  left_inv q := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective imQ2 q
    exact (Submodule.Quotient.eq imQ2).mpr
      ((mem_imQ2_iff _).mpr fun _ _ ↦ by simp [embedB2_apply, projB2_apply])

/-- Evaluation of `quotImQ2EquivB2` on a quotient coset `Submodule.Quotient.mk x`. -/
@[simp, grind =] theorem quotImQ2EquivB2_mk (x : SteenrodA2) :
    quotImQ2EquivB2 (Submodule.Quotient.mk x) = projB2 x := rfl

/-- Evaluation of `quotImQ2EquivB2.symm` embeds `y` via `embedB2`. -/
@[simp, grind =] theorem quotImQ2EquivB2_symm_apply (y : SteenrodB2) :
    quotImQ2EquivB2.symm y = Submodule.Quotient.mk (embedB2 y) := rfl

/-- Direct-sum `(ZMod 2)`-linear splitting `SteenrodA2 ≃ₗ[ZMod 2] SteenrodB2 × SteenrodB2` via
`(projB2, coeffQ2)`. -/
def splitA2Equiv : SteenrodA2 ≃ₗ[ZMod 2] SteenrodB2 × SteenrodB2 where
  toFun x := (projB2 x, coeffQ2 x); invFun p := embedB2 p.1 + iotaQ2 p.2
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  left_inv := embedB2_projB2_add_iotaQ2_coeffQ2
  right_inv p := by ext <;> simp

/-- Forward evaluation of `splitA2Equiv`. -/
@[simp, grind =] theorem splitA2Equiv_apply (x : SteenrodA2) :
    splitA2Equiv x = (projB2 x, coeffQ2 x) := rfl

/-- Inverse evaluation of `splitA2Equiv`. -/
@[simp, grind =] theorem splitA2Equiv_symm_apply (p : SteenrodB2 × SteenrodB2) :
    splitA2Equiv.symm p = embedB2 p.1 + iotaQ2 p.2 := rfl

/-- Coordinate-support submodule `{x : I → ZMod 2 | ∀ r, ¬ P r → x r = 0}`. -/
def supportSubmodule {I : Type} (P : I → Prop) : Submodule (ZMod 2) (I → ZMod 2) where
  carrier := {x | ∀ r : I, ¬ P r → x r = 0}; zero_mem' _ _ := rfl
  add_mem' hx hy r hr := by simp [hx r hr, hy r hr]
  smul_mem' _ _ hx r hr := by simp [hx r hr]

/-- Degree-`n` homogeneous subspace `𝒜(2)_n` of `SteenrodA2`. -/
def subspaceA2 (n : ℕ) : Submodule (ZMod 2) SteenrodA2 :=
  supportSubmodule fun r ↦ r.deg = n

/-- Membership criterion for the degree-`n` homogeneous subspace `subspaceA2 n`. -/
@[simp, grind =] theorem mem_subspaceA2_iff (n : ℕ) (x : SteenrodA2) :
    x ∈ subspaceA2 n ↔ ∀ r : MilnorBasisA2, r.deg ≠ n → x r = 0 := Iff.rfl

/-- Degree-`n` homogeneous subspace `ℬ(2)_n` of `SteenrodB2`. -/
def subspaceB2 (n : ℕ) : Submodule (ZMod 2) SteenrodB2 :=
  supportSubmodule fun s ↦ s.deg = n

/-- Membership criterion for the degree-`n` homogeneous subspace `subspaceB2 n`. -/
@[simp, grind =] theorem mem_subspaceB2_iff (n : ℕ) (y : SteenrodB2) :
    y ∈ subspaceB2 n ↔ ∀ s : MilnorBasisB2, s.deg ≠ n → y s = 0 := Iff.rfl

/-- Degree-`n` homogeneous `r₃ = 0` subspace `ℬ(2)_n ⊕ 0` inside `SteenrodA2`. -/
def subspaceBInA2 (n : ℕ) : Submodule (ZMod 2) SteenrodA2 :=
  supportSubmodule fun r ↦ r.deg = n ∧ r.snd.snd = 0

/-- Membership criterion for `subspaceBInA2 n`. -/
@[simp, grind =] theorem mem_subspaceBInA2_iff (n : ℕ) (x : SteenrodA2) :
    x ∈ subspaceBInA2 n ↔ ∀ r : MilnorBasisA2, ¬ (r.deg = n ∧ r.snd.snd = 0) → x r = 0 := Iff.rfl

/-- Degree-`n` homogeneous `r₃ = 1` subspace `Q₂ ℬ(2)_{n-7}` inside `SteenrodA2`. -/
def subspaceQInA2 (n : ℕ) : Submodule (ZMod 2) SteenrodA2 :=
  supportSubmodule fun r ↦ r.deg = n ∧ r.snd.snd = 1

/-- Membership criterion for `subspaceQInA2 n`. -/
@[simp, grind =] theorem mem_subspaceQInA2_iff (n : ℕ) (x : SteenrodA2) :
    x ∈ subspaceQInA2 n ↔ ∀ r : MilnorBasisA2, ¬ (r.deg = n ∧ r.snd.snd = 1) → x r = 0 := Iff.rfl

/-- Homogeneous direct-sum span `subspaceBInA2 n ⊔ subspaceQInA2 n = subspaceA2 n`. -/
theorem subspaceBInA2_sup_subspaceQInA2_eq_subspaceA2 (n : ℕ) :
    subspaceBInA2 n ⊔ subspaceQInA2 n = subspaceA2 n := by
  refine le_antisymm
    (sup_le (fun x hx r hr ↦ hx r fun h ↦ hr h.1) (fun x hx r hr ↦ hx r fun h ↦ hr h.1))
    fun x hx ↦ ?_
  rw [← embedB2_projB2_add_iotaQ2_coeffQ2 x]
  refine Submodule.add_mem_sup (fun ⟨r1, r2, r3⟩ hr ↦ ?_) (fun ⟨r1, r2, r3⟩ hr ↦ ?_)
  · fin_cases r3; exacts [hx _ fun hd ↦ hr ⟨hd, rfl⟩, rfl]
  · fin_cases r3; exacts [rfl, hx _ fun hd ↦ hr ⟨hd, rfl⟩]

/-- Homogeneous direct-sum disjointness `Disjoint (subspaceBInA2 n) (subspaceQInA2 n)`. -/
theorem disjoint_subspaceBInA2_subspaceQInA2 (n : ℕ) :
    Disjoint (subspaceBInA2 n) (subspaceQInA2 n) := by
  rw [Submodule.disjoint_def]; intro x hxB hxQ; ext ⟨r1, r2, r3⟩
  fin_cases r3
  exacts [hxQ (r1, r2, 0) fun h ↦ zero_ne_one h.2, hxB (r1, r2, 1) fun h ↦ one_ne_zero h.2]

/-- Projecting a basis vector with `r₃ = 0` yields the corresponding `SteenrodB2` basis vector. -/
@[simp] theorem projB2_basisA2_zero (r1 : Fin 8) (r2 : Fin 4) :
    projB2 (basisVec (r1, r2, (0 : Fin 2))) = basisVec (r1, r2) := by
  ext ⟨_, _⟩; simp [projB2_apply, Prod.ext_iff]

/-- Projecting a basis vector with `r₃ = 1` yields `0`. -/
@[simp] theorem projB2_basisA2_one (r1 : Fin 8) (r2 : Fin 4) :
    projB2 (basisVec (r1, r2, (1 : Fin 2))) = 0 := by ext ⟨_, _⟩; simp [projB2_apply]

/-- Image of a `SteenrodB2` basis vector under `iotaQ2` is the corresponding `r₃ = 1` basis vector
in `SteenrodA2`. -/
@[simp] theorem iotaQ2_basisB2 (s : MilnorBasisB2) :
    iotaQ2 (basisVec s) = basisVec (s.1, s.2, (1 : Fin 2)) := by
  ext ⟨_, _, r3⟩; fin_cases r3 <;> simp [Prod.ext_iff]

/-! ### Left Milnor `Sqᵃ` operators, Adem relations, and `Q₂`-equivariance -/

/-- Mod-`2` multiplicity vector `fun s ↦ (L.count s : ZMod 2)` of `L : List I`. -/
def vecOfList {I : Type} [DecidableEq I] (L : List I) : I → ZMod 2 := fun s ↦ (L.count s : ZMod 2)

/-- Coordinate evaluation of `vecOfList L` at `s`. -/
@[simp, grind =] theorem vecOfList_apply {I : Type} [DecidableEq I] (L : List I) (s : I) :
    vecOfList L s = (L.count s : ZMod 2) := rfl

/-- The empty list represents the zero vector under `vecOfList`. -/
@[simp] theorem vecOfList_nil {I : Type} [DecidableEq I] : vecOfList ([] : List I) = 0 := by
  ext; simp

/-- Prepending `r` to `L` adds `basisVec r` to `vecOfList L`. -/
@[simp] theorem vecOfList_cons {I : Type} [DecidableEq I] (r : I) (L : List I) :
    vecOfList (r :: L) = basisVec r + vecOfList L := by
  ext s
  by_cases h : s = r
  · subst h; simp [List.count_cons_self, add_comm]
  · simp [List.count_cons_of_ne (Ne.symm h), h]

/-- A singleton list `[r]` represents the standard basis vector `basisVec r`. -/
theorem vecOfList_singleton {I : Type} [DecidableEq I] (r : I) : vecOfList [r] = basisVec r := by
  simp

/-- Appending two lists corresponds to adding their mod-`2` multiplicity vectors. -/
@[simp] theorem vecOfList_append {I : Type} [DecidableEq I] (L₁ L₂ : List I) :
    vecOfList (L₁ ++ L₂) = vecOfList L₁ + vecOfList L₂ := by ext s; simp [List.count_append]

private lemma vecOfList_flatMap_range {I : Type} [DecidableEq I] (m : ℕ) (f : ℕ → List I) :
    vecOfList ((List.range m).flatMap f) = ∑ k ∈ Finset.range m, vecOfList (f k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, vecOfList_append, ih, Finset.sum_range_succ]; simp

private lemma zmod2_cast_eq_one_iff (n : ℕ) : (n : ZMod 2) = 1 ↔ n % 2 = 1 := by
  rw [← (ZMod.val_injective 2).eq_iff, ZMod.val_natCast, ZMod.val_one]

private lemma zmod2_mul_cast_eq_one_iff (n m : ℕ) :
    (n : ZMod 2) * (m : ZMod 2) = 1 ↔ (n * m) % 2 = 1 := by
  rw [← Nat.cast_mul, zmod2_cast_eq_one_iff]

private lemma zmod2_mul3_cast_eq_one_iff (n m k : ℕ) :
    (n : ZMod 2) * (m : ZMod 2) * (k : ZMod 2) = 1 ↔ (n * m * k) % 2 = 1 := by
  rw [← Nat.cast_mul, ← Nat.cast_mul, zmod2_cast_eq_one_iff]

private lemma vecOfList_apply_eq_zero_of_not_mem {I : Type} [DecidableEq I] {L : List I} {s : I}
    (h : s ∉ L) : vecOfList L s = 0 := by simp [List.count_eq_zero_of_not_mem h]

private lemma vecOfList_eq_iff {I : Type} [DecidableEq I] (L₁ L₂ : List I) :
    vecOfList L₁ = vecOfList L₂ ↔ ∀ s ∈ L₁ ++ L₂, vecOfList L₁ s = vecOfList L₂ s := by
  refine ⟨fun h s _ ↦ congrFun h s, fun h ↦ funext fun s ↦ ?_⟩
  by_cases hs : s ∈ L₁ ++ L₂
  · exact h s hs
  · rw [List.mem_append, not_or] at hs
    rw [vecOfList_apply_eq_zero_of_not_mem hs.1, vecOfList_apply_eq_zero_of_not_mem hs.2]

/-- `(ZMod 2)`-linear endomorphism of `I → ZMod 2` associated with `M : I → List I`. -/
def linearMapOfList {I : Type} [Fintype I] [DecidableEq I] (M : I → List I) :
    (I → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) where
  toFun x s := ∑ r : I, x r * vecOfList (M r) s
  map_add' _ _ := by ext s; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext s; simp [mul_assoc, Finset.mul_sum]

/-- Coordinate formula for `linearMapOfList M x` at `s`. -/
@[simp, grind =] theorem linearMapOfList_apply {I : Type} [Fintype I] [DecidableEq I]
    (M : I → List I) (x : I → ZMod 2) (s : I) :
    linearMapOfList M x s = ∑ r : I, x r * vecOfList (M r) s := rfl

/-- Action of `linearMapOfList M` on the standard basis vector `basisVec r`. -/
@[simp] theorem linearMapOfList_basisVec {I : Type} [Fintype I] [DecidableEq I]
    (M : I → List I) (r : I) : linearMapOfList M (basisVec r) = vecOfList (M r) := by
  ext; simp [linearMapOfList_apply]

/-- Action of `linearMapOfList M` on a list-encoded vector `vecOfList L` via `List.flatMap`. -/
@[simp] theorem linearMapOfList_vecOfList {I : Type} [Fintype I] [DecidableEq I]
    (M : I → List I) (L : List I) : linearMapOfList M (vecOfList L) = vecOfList (L.flatMap M) := by
  induction L with
  | nil => simp
  | cons r L ih => simp [vecOfList_cons, ih]

/-- Composition of two list-encoded linear endomorphisms via `List.flatMap`. -/
@[simp] theorem linearMapOfList_comp {I : Type} [Fintype I] [DecidableEq I]
    (M₁ M₂ : I → List I) :
    linearMapOfList M₁ ∘ₗ linearMapOfList M₂ = linearMapOfList (fun r ↦ (M₂ r).flatMap M₁) :=
  linearMap_ext_basisVec fun r _ ↦ by simp

/-- Sum of two list-encoded linear endomorphisms via list concatenation. -/
@[simp] theorem linearMapOfList_add {I : Type} [Fintype I] [DecidableEq I]
    (M₁ M₂ : I → List I) :
    linearMapOfList M₁ + linearMapOfList M₂ = linearMapOfList (fun r ↦ M₁ r ++ M₂ r) :=
  linearMap_ext_basisVec fun r _ ↦ by simp

/-- Scalar multiple of a list-encoded linear endomorphism over `ZMod 2`. -/
@[simp] theorem linearMapOfList_smul {I : Type} [Fintype I] [DecidableEq I]
    (c : ZMod 2) (M : I → List I) :
    c • linearMapOfList M = linearMapOfList (fun r ↦ if c = 1 then M r else []) :=
  linearMap_ext_basisVec fun r _ ↦ by
    by_cases hc : c = 1
    · simp [hc]
    · simp [show c = 0 by revert c hc; decide]

private lemma linearMapOfList_eq_iff {I : Type} [Fintype I] [DecidableEq I]
    (M₁ M₂ : I → List I) :
    linearMapOfList M₁ = linearMapOfList M₂ ↔
      ∀ r : I, ∀ s ∈ M₁ r ++ M₂ r, vecOfList (M₁ r) s = vecOfList (M₂ r) s := by
  refine ⟨fun h r ↦ ?_, fun h ↦ linearMap_ext_basisVec fun r _ ↦ ?_⟩
  · rw [← vecOfList_eq_iff, ← linearMapOfList_basisVec, ← linearMapOfList_basisVec, h]
  · rw [linearMapOfList_basisVec, linearMapOfList_basisVec, vecOfList_eq_iff]; exact h r

/-- Mod-`2` Milnor trinomial weight
`binom(a + r₁ - 3i - 4j, r₁ - i) * binom(r₂ + i - j, i) * binom(r₃ + j, j) : ZMod 2`. -/
def milnorBinomMod2 (a r1 r2 r3 i j : ℕ) : ZMod 2 :=
  (Nat.choose (a + r1 - 3 * i - 4 * j) (r1 - i) : ZMod 2) *
    (Nat.choose (r2 + i - j) i : ZMod 2) * (Nat.choose (r3 + j) j : ZMod 2)

/-- Unfolding formula for the mod-`2` Milnor trinomial weight `milnorBinomMod2`. -/
@[simp, grind =] theorem milnorBinomMod2_apply (a r1 r2 r3 i j : ℕ) :
    milnorBinomMod2 a r1 r2 r3 i j = (Nat.choose (a + r1 - 3 * i - 4 * j) (r1 - i) : ZMod 2) *
        (Nat.choose (r2 + i - j) i : ZMod 2) * (Nat.choose (r3 + j) j : ZMod 2) := rfl

/-- The `(j, i)`-summand of the left Milnor product `Sqᵃ · Sq(r₁, r₂, r₃)` in `SteenrodA2`. -/
def milnorSummandA2 (a : ℕ) : MilnorBasisA2 → ℕ → ℕ → SteenrodA2
  | (r1, r2, r3), j, i =>
    if 2 * i + 4 * j ≤ a then
      if h1 : a + r1.val - 3 * i - 4 * j < 8 then
        if h2 : r2.val + i - j < 4 then
          if h3 : r3.val + j < 2 then
            milnorBinomMod2 a r1.val r2.val r3.val i j •
              basisA2 (⟨a + r1.val - 3 * i - 4 * j, h1⟩, ⟨r2.val + i - j, h2⟩, ⟨r3.val + j, h3⟩)
          else 0
        else 0
      else 0
    else 0

/-- Explicit Milnor product double sum for `Sqᵃ · Sq(r₁, r₂, r₃)` in `SteenrodA2`. -/
def milnorBasisSumA2 (a : ℕ) : MilnorBasisA2 → SteenrodA2
  | (r1, r2, r3) =>
    ∑ j ∈ Finset.range (min r2.val (a / 4) + 1),
      ∑ i ∈ Finset.range (min r1.val ((a - 4 * j) / 2) + 1), milnorSummandA2 a (r1, r2, r3) j i

/-- Active output list `M_{𝒜(2), a}(r)` of `Sqᵃ · Sq(r₁, r₂, r₃)` in `MilnorBasisA2`. -/
def milnorSqTermsA2 (a : ℕ) : MilnorBasisA2 → List MilnorBasisA2
  | (r1, r2, r3) =>
    (List.range (min r2.val (a / 4) + 1)).flatMap fun j ↦
      (List.range (min r1.val ((a - 4 * j) / 2) + 1)).flatMap fun i ↦
        if 2 * i + 4 * j ≤ a then
          if h1 : a + r1.val - 3 * i - 4 * j < 8 then
            if h2 : r2.val + i - j < 4 then
              if h3 : r3.val + j < 2 then
                if ((a + r1.val - 3 * i - 4 * j).choose (r1.val - i) *
                    (r2.val + i - j).choose i * (r3.val + j).choose j) % 2 = 1 then
                  [(⟨a + r1.val - 3 * i - 4 * j, h1⟩, ⟨r2.val + i - j, h2⟩, ⟨r3.val + j, h3⟩)]
                else []
              else []
            else []
          else []
        else []

/-- Left Milnor operator `Sqᵃ : SteenrodA2 →ₗ[ZMod 2] SteenrodA2`. -/
def milnorSqA2 (a : ℕ) : SteenrodA2 →ₗ[ZMod 2] SteenrodA2 := linearMapOfList (milnorSqTermsA2 a)

/-- Definitional characterization of `milnorSqA2 a` via `linearMapOfList`. -/
theorem milnorSqA2_def (a : ℕ) : milnorSqA2 a = linearMapOfList (milnorSqTermsA2 a) := rfl

/-- Action of `milnorSqA2 a` on a standard basis vector `basisVec r` in `SteenrodA2`. -/
@[simp] theorem milnorSqA2_basisA2 (a : ℕ) (r : MilnorBasisA2) :
    milnorSqA2 a (basisVec r) = vecOfList (milnorSqTermsA2 a r) :=
  linearMapOfList_basisVec (milnorSqTermsA2 a) r

/-- On each basis vector `basisA2 r`, `milnorSqA2 a` coincides with `milnorBasisSumA2 a r`. -/
theorem milnorSqA2_basisA2_eq_milnorBasisSumA2 (a : ℕ) (r : MilnorBasisA2) :
    milnorSqA2 a (basisA2 r) = milnorBasisSumA2 a r := by
  rcases r with ⟨r1, r2, r3⟩
  rw [milnorSqA2_basisA2, milnorSqTermsA2, vecOfList_flatMap_range, milnorBasisSumA2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [vecOfList_flatMap_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [milnorSummandA2]
  split_ifs with hcond h1 h2 h3 hb
  · rw [vecOfList_singleton, milnorBinomMod2_apply, (zmod2_mul3_cast_eq_one_iff _ _ _).mpr hb,
      one_smul]
  · have h0 : milnorBinomMod2 a r1.val r2.val r3.val i j = 0 := by
      rw [milnorBinomMod2_apply, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff_even,
        Nat.even_iff]
      omega
    rw [vecOfList_nil, h0, zero_smul]
  all_goals exact vecOfList_nil

/-- The `i`-th summand of the left Milnor product `Sqᵃ · Sq(r₁, r₂)` in `SteenrodB2`. -/
def milnorSummandB2 (a : ℕ) : MilnorBasisB2 → ℕ → SteenrodB2
  | (r1, r2), i =>
    if 2 * i ≤ a then
      if h1 : a + r1.val - 3 * i < 8 then
        if h2 : r2.val + i < 4 then
          ((Nat.choose (a + r1.val - 3 * i) (r1.val - i) : ZMod 2) *
            (Nat.choose (r2.val + i) i : ZMod 2)) •
              basisB2 (⟨a + r1.val - 3 * i, h1⟩, ⟨r2.val + i, h2⟩)
        else 0
      else 0
    else 0

/-- Explicit Milnor product sum for `Sqᵃ · Sq(r₁, r₂)` in `SteenrodB2`. -/
def milnorBasisSumB2 (a : ℕ) : MilnorBasisB2 → SteenrodB2
  | (r1, r2) => ∑ i ∈ Finset.range (min r1.val (a / 2) + 1), milnorSummandB2 a (r1, r2) i

/-- Active output list `M_{ℬ(2), a}(s)` of `Sqᵃ · Sq(r₁, r₂)` in `MilnorBasisB2`. -/
def milnorSqTermsB2 (a : ℕ) : MilnorBasisB2 → List MilnorBasisB2
  | (r1, r2) =>
    (List.range (min r1.val (a / 2) + 1)).flatMap fun i ↦
      if 2 * i ≤ a then
        if h1 : a + r1.val - 3 * i < 8 then
          if h2 : r2.val + i < 4 then
            if ((a + r1.val - 3 * i).choose (r1.val - i) * (r2.val + i).choose i) % 2 = 1 then
              [(⟨a + r1.val - 3 * i, h1⟩, ⟨r2.val + i, h2⟩)]
            else []
          else []
        else []
      else []

/-- Left Milnor operator `Sqᵃ : SteenrodB2 →ₗ[ZMod 2] SteenrodB2`. -/
def milnorSqB2 (a : ℕ) : SteenrodB2 →ₗ[ZMod 2] SteenrodB2 := linearMapOfList (milnorSqTermsB2 a)

/-- Definitional characterization of `milnorSqB2 a` via `linearMapOfList`. -/
theorem milnorSqB2_def (a : ℕ) : milnorSqB2 a = linearMapOfList (milnorSqTermsB2 a) := rfl

/-- Action of `milnorSqB2 a` on a standard basis vector `basisVec s` in `SteenrodB2`. -/
@[simp] theorem milnorSqB2_basisB2 (a : ℕ) (s : MilnorBasisB2) :
    milnorSqB2 a (basisVec s) = vecOfList (milnorSqTermsB2 a s) :=
  linearMapOfList_basisVec (milnorSqTermsB2 a) s

/-- On each basis vector `basisB2 s`, `milnorSqB2 a` coincides with `milnorBasisSumB2 a s`. -/
theorem milnorSqB2_basisB2_eq_milnorBasisSumB2 (a : ℕ) (s : MilnorBasisB2) :
    milnorSqB2 a (basisB2 s) = milnorBasisSumB2 a s := by
  rcases s with ⟨r1, r2⟩
  rw [milnorSqB2_basisB2, milnorSqTermsB2, vecOfList_flatMap_range, milnorBasisSumB2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [milnorSummandB2]
  split_ifs with hcond h1 h2 hb
  · rw [vecOfList_singleton, (zmod2_mul_cast_eq_one_iff _ _).mpr hb, one_smul]
  · have h0 : (Nat.choose (a + r1.val - 3 * i) (r1.val - i) : ZMod 2) *
        (Nat.choose (r2.val + i) i : ZMod 2) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff_even, Nat.even_iff]; omega
    rw [vecOfList_nil, h0, zero_smul]
  all_goals exact vecOfList_nil

private lemma linearMapOfList_maps_deg {I : Type} [Fintype I] [DecidableEq I] (deg : I → ℕ)
    {M : I → List I} {a d : ℕ} (hdeg : ∀ {r s : I}, s ∈ M r → deg s = deg r + a)
    {x : I → ZMod 2} (hx : x ∈ supportSubmodule fun r ↦ deg r = d) :
    linearMapOfList M x ∈ supportSubmodule fun s ↦ deg s = d + a := fun s hs ↦ by
  rw [← sum_smul_basisVec x, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hr : deg r = d
  · rw [map_smul, Pi.smul_apply, linearMapOfList_basisVec,
      vecOfList_apply_eq_zero_of_not_mem fun hm ↦ (by omega : deg s ≠ deg r + a) (hdeg hm),
      smul_zero]
  · simp [hx r hr]

private lemma deg_of_mem_milnorSqTermsA2 {a : ℕ} {r s : MilnorBasisA2}
    (hs : s ∈ milnorSqTermsA2 a r) : s.deg = r.deg + a := by
  rcases r with ⟨r1, r2, r3⟩
  simp only [milnorSqTermsA2, List.mem_flatMap, List.mem_range] at hs
  rcases hs with ⟨j, _, i, _, h⟩
  split_ifs at h with hcond h1 h2 h3 hb
  · simp only [List.mem_singleton] at h; subst h; simp only [MilnorBasisA2.deg_mk]; omega
  all_goals nomatch h

/-- `milnorSqA2 a` shifts homogeneous degree `d ↦ d + a` on `SteenrodA2`. -/
theorem milnorSqA2_maps_subspaceA2 (a d : ℕ) {x : SteenrodA2} (hx : x ∈ subspaceA2 d) :
    milnorSqA2 a x ∈ subspaceA2 (d + a) :=
  linearMapOfList_maps_deg MilnorBasisA2.deg (fun hm ↦ deg_of_mem_milnorSqTermsA2 hm) hx

private lemma deg_of_mem_milnorSqTermsB2 {a : ℕ} {r s : MilnorBasisB2}
    (hs : s ∈ milnorSqTermsB2 a r) : s.deg = r.deg + a := by
  rcases r with ⟨r1, r2⟩
  simp only [milnorSqTermsB2, List.mem_flatMap, List.mem_range] at hs
  rcases hs with ⟨i, _, h⟩
  split_ifs at h with hcond h1 h2 hb
  · simp only [List.mem_singleton] at h; subst h; simp only [MilnorBasisB2.deg_mk]; omega
  all_goals nomatch h

/-- `milnorSqB2 a` shifts homogeneous degree `d ↦ d + a` on `SteenrodB2`. -/
theorem milnorSqB2_maps_subspaceB2 (a d : ℕ) {x : SteenrodB2} (hx : x ∈ subspaceB2 d) :
    milnorSqB2 a x ∈ subspaceB2 (d + a) :=
  linearMapOfList_maps_deg MilnorBasisB2.deg (fun hm ↦ deg_of_mem_milnorSqTermsB2 hm) hx

/-- The active output list of `Sq⁰` on any `MilnorBasisA2` basis index `r` is `[r]`. -/
@[simp] theorem milnorSqTermsA2_zero (r : MilnorBasisA2) : milnorSqTermsA2 0 r = [r] := by
  revert r; decide

/-- The active output list of `Sq⁰` on any `MilnorBasisB2` basis index `s` is `[s]`. -/
@[simp] theorem milnorSqTermsB2_zero (s : MilnorBasisB2) : milnorSqTermsB2 0 s = [s] := by
  simp [milnorSqTermsB2]

/-- `Sq⁰ = id` on `SteenrodA2`. -/
@[simp, grind =] theorem milnorSqA2_zero : milnorSqA2 0 = LinearMap.id :=
  linearMap_ext_basisVec fun _ _ ↦ by rw [milnorSqA2_basisA2, milnorSqTermsA2_zero]; simp

/-- `Sq⁰ = id` on `SteenrodB2`. -/
@[simp, grind =] theorem milnorSqB2_zero : milnorSqB2 0 = LinearMap.id :=
  linearMap_ext_basisVec fun _ _ ↦ by rw [milnorSqB2_basisB2, milnorSqTermsB2_zero]; simp

/-- A list-encoded linear endomorphism vanishes whenever every row list is empty. -/
private lemma linearMapOfList_eq_zero_of_empty {I : Type} [Fintype I] [DecidableEq I]
    {M : I → List I} (h : ∀ r s : I, s ∉ M r) : linearMapOfList M = 0 :=
  linearMap_ext_basisVec fun r _ ↦ by
    rw [linearMapOfList_basisVec, List.eq_nil_iff_forall_not_mem.mpr (h r), vecOfList_nil]; rfl

/-- Top-degree vanishing: `milnorSqA2 a = 0` on `SteenrodA2` for all `24 ≤ a`. -/
theorem milnorSqA2_eq_zero_of_ge_twenty_four {a : ℕ} (ha : 24 ≤ a) : milnorSqA2 a = 0 :=
  linearMapOfList_eq_zero_of_empty fun _ s hs ↦ by
    have := deg_of_mem_milnorSqTermsA2 hs; have := s.deg_le_twenty_three; omega

/-- Top-degree vanishing: `milnorSqB2 a = 0` on `SteenrodB2` for all `17 ≤ a`. -/
theorem milnorSqB2_eq_zero_of_ge_seventeen {a : ℕ} (ha : 17 ≤ a) : milnorSqB2 a = 0 :=
  linearMapOfList_eq_zero_of_empty fun _ t ht ↦ by
    have := deg_of_mem_milnorSqTermsB2 ht; have := t.deg_le_sixteen; omega

private def ademRhsTerms {I : Type} (M : ℕ → I → List I) (a b : ℕ) (r : I) : List I :=
  (List.range (a / 2 + 1)).flatMap fun j ↦
    if (b - 1 - j).choose (a - 2 * j) % 2 = 1 then (M j r).flatMap (M (a + b - j)) else []

private lemma sum_ademCoeff_linearMapOfList {I : Type} [Fintype I] [DecidableEq I]
    (M : ℕ → I → List I) (a b : ℕ) :
    (∑ j ∈ Finset.range (a / 2 + 1),
        ademCoeff a b j • (linearMapOfList (M (a + b - j)) ∘ₗ linearMapOfList (M j))) =
      linearMapOfList (ademRhsTerms M a b) := by
  change _ = linearMapOfList fun r ↦ (List.range (a / 2 + 1)).flatMap fun j ↦
    if (b - 1 - j).choose (a - 2 * j) % 2 = 1 then (M j r).flatMap (M (a + b - j)) else []
  generalize a / 2 + 1 = m
  induction m with
  | zero => exact (linearMap_ext_basisVec fun r _ ↦ by simp).symm
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, linearMapOfList_comp, linearMapOfList_smul,
      linearMapOfList_add]
    congr 1; ext r; simp [List.flatMap_append, ademCoeff_eq_one_iff]

private def ademCountEq {I : Type} [DecidableEq I] (M : ℕ → I → List I) (a b : ℕ) (r : I) : Bool :=
  let lhs := (M b r).flatMap (M a)
  let rhs := ademRhsTerms M a b r
  (lhs ++ rhs).all fun s ↦ decide (lhs.count s % 2 = rhs.count s % 2)

private lemma vecOfList_eq_of_ademCountEq {I : Type} [DecidableEq I] {M : ℕ → I → List I}
    {a b : ℕ} {r : I} (h : ademCountEq M a b r = true) :
    ∀ s ∈ (M b r).flatMap (M a) ++ ademRhsTerms M a b r,
      vecOfList ((M b r).flatMap (M a)) s = vecOfList (ademRhsTerms M a b r) s := by
  intro s hs
  rw [vecOfList_apply, vecOfList_apply, ZMod.natCast_eq_natCast_iff']
  exact of_decide_eq_true (List.all_eq_true.mp h s hs)

private def isBoundedAdemPair (a b : ℕ) : Bool :=
  decide (0 < a ∧ a < 2 * b) &&
    (List.range (a / 2 + 1)).all fun j ↦
      !(decide ((b - 1 - j).choose (a - 2 * j) % 2 = 1)) || decide (a + b - j ≤ 7)

private lemma isBoundedAdemPair_of_hyps {a b : ℕ} (ha : 0 < a) (hab : a < 2 * b)
    (h_range : ∀ j ≤ a / 2, ademCoeff a b j = 1 → a + b - j ≤ 7) :
    isBoundedAdemPair a b = true := by
  simp only [isBoundedAdemPair, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨ha, hab⟩, fun j hj ↦ ?_⟩
  by_cases hodd : (b - 1 - j).choose (a - 2 * j) % 2 = 1
  · exact Or.inr (h_range j (by omega) ((ademCoeff_eq_one_iff a b j).mpr hodd))
  · exact Or.inl (decide_eq_false hodd)

private lemma milnorSqTermsA2_ademCountEq :
    ∀ aFin bFin : Fin 8, isBoundedAdemPair aFin.1 bFin.1 = true →
      ∀ r : MilnorBasisA2, ademCountEq milnorSqTermsA2 aFin.1 bFin.1 r = true := by decide

private lemma milnorSqTermsB2_ademCountEq :
    ∀ aFin bFin : Fin 8, isBoundedAdemPair aFin.1 bFin.1 = true →
      ∀ r : MilnorBasisB2, ademCountEq milnorSqTermsB2 aFin.1 bFin.1 r = true := by decide

/-- Adem relations on `SteenrodA2`: for `0 < a ≤ 7`, `b ≤ 7`, `a < 2 * b`, when every `j ≤ a / 2`
with `ademCoeff a b j = 1` satisfies `a + b - j ≤ 7`,
`milnorSqA2 a ∘ₗ milnorSqA2 b = ∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j •
(milnorSqA2 (a + b - j) ∘ₗ milnorSqA2 j)`. -/
theorem milnorSqA2_comp_eq_sum_ademCoeff {a b : ℕ} (ha : 0 < a) (ha7 : a ≤ 7) (hb7 : b ≤ 7)
    (hab : a < 2 * b) (h_range : ∀ j ≤ a / 2, ademCoeff a b j = 1 → a + b - j ≤ 7) :
    milnorSqA2 a ∘ₗ milnorSqA2 b = ∑ j ∈ Finset.range (a / 2 + 1),
        ademCoeff a b j • (milnorSqA2 (a + b - j) ∘ₗ milnorSqA2 j) := by
  simp only [milnorSqA2_def]
  rw [sum_ademCoeff_linearMapOfList, linearMapOfList_comp, linearMapOfList_eq_iff]
  intro r
  exact vecOfList_eq_of_ademCountEq (milnorSqTermsA2_ademCountEq ⟨a, by omega⟩ ⟨b, by omega⟩
    (isBoundedAdemPair_of_hyps ha hab h_range) r)

/-- Adem relations on `SteenrodB2`: for `0 < a ≤ 7`, `b ≤ 7`, `a < 2 * b`, when every `j ≤ a / 2`
with `ademCoeff a b j = 1` satisfies `a + b - j ≤ 7`,
`milnorSqB2 a ∘ₗ milnorSqB2 b = ∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j •
(milnorSqB2 (a + b - j) ∘ₗ milnorSqB2 j)`. -/
theorem milnorSqB2_comp_eq_sum_ademCoeff {a b : ℕ} (ha : 0 < a) (ha7 : a ≤ 7) (hb7 : b ≤ 7)
    (hab : a < 2 * b) (h_range : ∀ j ≤ a / 2, ademCoeff a b j = 1 → a + b - j ≤ 7) :
    milnorSqB2 a ∘ₗ milnorSqB2 b = ∑ j ∈ Finset.range (a / 2 + 1),
        ademCoeff a b j • (milnorSqB2 (a + b - j) ∘ₗ milnorSqB2 j) := by
  simp only [milnorSqB2_def]
  rw [sum_ademCoeff_linearMapOfList, linearMapOfList_comp, linearMapOfList_eq_iff]
  intro r
  exact vecOfList_eq_of_ademCountEq (milnorSqTermsB2_ademCountEq ⟨a, by omega⟩ ⟨b, by omega⟩
    (isBoundedAdemPair_of_hyps ha hab h_range) r)

private lemma sq_two_comp_two_of_adem {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {sq : ℕ → V →ₗ[ZMod 2] V} (hz : sq 0 = LinearMap.id)
    (had : ∀ {a b : ℕ}, 0 < a → a ≤ 7 → b ≤ 7 → a < 2 * b →
      (∀ j ≤ a / 2, ademCoeff a b j = 1 → a + b - j ≤ 7) →
      sq a ∘ₗ sq b = ∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j • (sq (a + b - j) ∘ₗ sq j)) :
    sq 2 ∘ₗ sq 2 = sq 1 ∘ₗ sq 2 ∘ₗ sq 1 := by
  have h22 := had (a := 2) (b := 2) (by decide) (by decide) (by decide) (by decide)
    (by intro j hj; interval_cases j <;> decide)
  have h12 := had (a := 1) (b := 2) (by decide) (by decide) (by decide) (by decide)
    (by intro j hj; interval_cases j; decide)
  simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.reduceSub, ademCoeff_two_two_zero, ademCoeff_two_two_one,
    ademCoeff_one_two_zero, zero_smul, one_smul, hz, LinearMap.comp_id] at h22 h12
  rw [h22, ← h12, LinearMap.comp_assoc]

private lemma sq_four_comp_four_of_adem {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {sq : ℕ → V →ₗ[ZMod 2] V}
    (had : ∀ {a b : ℕ}, 0 < a → a ≤ 7 → b ≤ 7 → a < 2 * b →
      (∀ j ≤ a / 2, ademCoeff a b j = 1 → a + b - j ≤ 7) →
      sq a ∘ₗ sq b = ∑ j ∈ Finset.range (a / 2 + 1), ademCoeff a b j • (sq (a + b - j) ∘ₗ sq j)) :
    sq 4 ∘ₗ sq 4 = sq 6 ∘ₗ sq 2 + sq 7 ∘ₗ sq 1 := by
  have h44 := had (a := 4) (b := 4) (by decide) (by decide) (by decide) (by decide)
    (by intro j hj; interval_cases j <;> decide)
  have hc0 : ademCoeff 4 4 0 = 0 := by rw [ademCoeff_def]; decide
  have hc1 : ademCoeff 4 4 1 = 1 := by rw [ademCoeff_def]; decide
  have hc2 : ademCoeff 4 4 2 = 1 := ademCoeff_two_mul_left 4 2
  rw [(rfl : 4 / 2 + 1 = 3)] at h44
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hc0, hc1, hc2, zero_smul, one_smul] at h44
  rw [h44, add_comm]

/-- Adem relation `Sq² ∘ Sq² = Sq¹ ∘ Sq² ∘ Sq¹` on `SteenrodA2`. -/
theorem milnorSqA2_two_comp_two :
    milnorSqA2 2 ∘ₗ milnorSqA2 2 = milnorSqA2 1 ∘ₗ milnorSqA2 2 ∘ₗ milnorSqA2 1 :=
  sq_two_comp_two_of_adem milnorSqA2_zero milnorSqA2_comp_eq_sum_ademCoeff

/-- Adem relation `Sq² ∘ Sq² = Sq¹ ∘ Sq² ∘ Sq¹` on `SteenrodB2`. -/
theorem milnorSqB2_two_comp_two :
    milnorSqB2 2 ∘ₗ milnorSqB2 2 = milnorSqB2 1 ∘ₗ milnorSqB2 2 ∘ₗ milnorSqB2 1 :=
  sq_two_comp_two_of_adem milnorSqB2_zero milnorSqB2_comp_eq_sum_ademCoeff

/-- Adem relation `Sq⁴ ∘ Sq⁴ = Sq⁶ ∘ Sq² + Sq⁷ ∘ Sq¹` on `SteenrodA2`. -/
theorem milnorSqA2_four_comp_four :
    milnorSqA2 4 ∘ₗ milnorSqA2 4 = milnorSqA2 6 ∘ₗ milnorSqA2 2 + milnorSqA2 7 ∘ₗ milnorSqA2 1 :=
  sq_four_comp_four_of_adem milnorSqA2_comp_eq_sum_ademCoeff

/-- Adem relation `Sq⁴ ∘ Sq⁴ = Sq⁶ ∘ Sq² + Sq⁷ ∘ Sq¹` on `SteenrodB2`. -/
theorem milnorSqB2_four_comp_four :
    milnorSqB2 4 ∘ₗ milnorSqB2 4 = milnorSqB2 6 ∘ₗ milnorSqB2 2 + milnorSqB2 7 ∘ₗ milnorSqB2 1 :=
  sq_four_comp_four_of_adem milnorSqB2_comp_eq_sum_ademCoeff

/-- Unrestricted `Sqᵃ`-equivariance of `projB2`: `projB2 ∘ₗ milnorSqA2 a = milnorSqB2 a ∘ₗ projB2`
for every `a : ℕ`. -/
theorem projB2_comp_milnorSqA2 (a : ℕ) : projB2 ∘ₗ milnorSqA2 a = milnorSqB2 a ∘ₗ projB2 := by
  refine linearMap_ext_basisVec fun ⟨r1, r2, r3⟩ _ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    (rfl : basisVec (r1, r2, r3) = basisA2 (r1, r2, r3)),
    milnorSqA2_basisA2_eq_milnorBasisSumA2, milnorBasisSumA2, map_sum]
  fin_cases r3 <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [projB2_basisA2_zero, milnorSqB2_basisB2_eq_milnorBasisSumB2, milnorBasisSumB2,
      Finset.sum_eq_single 0]
    · rw [map_sum]; refine Finset.sum_congr (by simp) fun i _ ↦ ?_
      dsimp only [milnorSummandA2, milnorSummandB2]
      simp only [milnorBinomMod2_apply, Fin.val_zero, mul_zero, add_zero, Nat.sub_zero,
        zero_lt_two, ↓reduceDIte, Nat.choose_self, Nat.cast_one, mul_one]
      split_ifs <;> simp [projB2_basisA2_zero]
    · intro j _ hj; rw [map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      dsimp only [milnorSummandA2]; split_ifs with h1 h2 h3 h4
      · rw [map_smul, show (⟨(0 : Fin 2).1 + j, h4⟩ : Fin 2) = 1 by ext; simp at h4 ⊢; omega,
          projB2_basisA2_one, smul_zero]
      all_goals exact map_zero projB2
    · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
  · rw [projB2_basisA2_one, map_zero]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp only [milnorSummandA2]; split_ifs with h1 h2 h3 h4
    · rw [map_smul, show (⟨(1 : Fin 2).1 + j, h4⟩ : Fin 2) = 1 by ext; simp at h4 ⊢; omega,
        projB2_basisA2_one, smul_zero]
    all_goals exact map_zero projB2

/-- Pointwise `Sqᵃ`-equivariance `projB2 (milnorSqA2 a x) = milnorSqB2 a (projB2 x)`. -/
theorem projB2_milnorSqA2 (a : ℕ) (x : SteenrodA2) :
    projB2 (milnorSqA2 a x) = milnorSqB2 a (projB2 x) :=
  DFunLike.congr_fun (projB2_comp_milnorSqA2 a) x

/-- Unrestricted `Sqᵃ`-equivariance of `iotaQ2`: `milnorSqA2 a ∘ₗ iotaQ2 = iotaQ2 ∘ₗ milnorSqB2 a`
for every `a : ℕ`. -/
theorem milnorSqA2_comp_iotaQ2 (a : ℕ) : milnorSqA2 a ∘ₗ iotaQ2 = iotaQ2 ∘ₗ milnorSqB2 a := by
  refine linearMap_ext_basisVec fun ⟨r1, r2⟩ _ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    (rfl : basisVec (r1, r2) = basisB2 (r1, r2)), iotaQ2_basisB2,
    milnorSqA2_basisA2_eq_milnorBasisSumA2, milnorSqB2_basisB2_eq_milnorBasisSumB2,
    milnorBasisSumA2, milnorBasisSumB2, map_sum, Finset.sum_eq_single 0]
  · refine Finset.sum_congr (by simp) fun i _ ↦ ?_
    dsimp only [milnorSummandA2, milnorSummandB2]
    simp only [milnorBinomMod2_apply, Fin.val_one, mul_zero, add_zero, Nat.sub_zero,
      (by decide : 1 < 2), ↓reduceDIte, Nat.choose_zero_right, Nat.cast_one, mul_one]
    split_ifs <;> simp [iotaQ2_basisB2]
  · intro j _ hj; refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp only [milnorSummandA2]; split_ifs with h1 h2 h3 h4
    · simp only [Fin.val_one] at h4; omega
    all_goals rfl
  · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0

/-- Pointwise `Sqᵃ`-equivariance `milnorSqA2 a (iotaQ2 y) = iotaQ2 (milnorSqB2 a y)`. -/
theorem milnorSqA2_iotaQ2 (a : ℕ) (y : SteenrodB2) :
    milnorSqA2 a (iotaQ2 y) = iotaQ2 (milnorSqB2 a y) :=
  DFunLike.congr_fun (milnorSqA2_comp_iotaQ2 a) y

/-- Unrestricted `Sqᵃ`-equivariance of `mulQ2`: `milnorSqA2 a ∘ₗ mulQ2 = mulQ2 ∘ₗ milnorSqA2 a`
for every `a : ℕ`. -/
theorem milnorSqA2_comp_mulQ2 (a : ℕ) : milnorSqA2 a ∘ₗ mulQ2 = mulQ2 ∘ₗ milnorSqA2 a := by
  have h : mulQ2 = iotaQ2 ∘ₗ projB2 := LinearMap.ext fun x ↦ (iotaQ2_projB2 x).symm
  rw [h, ← LinearMap.comp_assoc, milnorSqA2_comp_iotaQ2 a, LinearMap.comp_assoc,
    ← projB2_comp_milnorSqA2 a, ← LinearMap.comp_assoc]

/-- Pointwise `Sqᵃ`-equivariance `milnorSqA2 a (mulQ2 x) = mulQ2 (milnorSqA2 a x)`. -/
theorem milnorSqA2_mulQ2 (a : ℕ) (x : SteenrodA2) :
    milnorSqA2 a (mulQ2 x) = mulQ2 (milnorSqA2 a x) :=
  DFunLike.congr_fun (milnorSqA2_comp_mulQ2 a) x

/-- For every `a : ℕ`, `imQ2` is invariant under `milnorSqA2 a`. -/
theorem imQ2_map_milnorSqA2_le (a : ℕ) : Submodule.map (milnorSqA2 a) imQ2 ≤ imQ2 := by
  rintro _ ⟨x, ⟨y, rfl⟩, rfl⟩; rw [milnorSqA2_mulQ2 a]; exact ⟨milnorSqA2 a y, rfl⟩
end AlgebraicTopology
