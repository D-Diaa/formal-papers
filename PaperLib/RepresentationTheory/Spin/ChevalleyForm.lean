module

public import Mathlib.FieldTheory.IsSepClosed
public import PaperLib.LinearAlgebra.ExteriorAlgebra.KunnethIntegration
public import PaperLib.RepresentationTheory.Invariant.Form.Pairing
public import TauCeti.RepresentationTheory.Spin.HalfSpin.Basic
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Even
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Odd

import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Pin.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.RepresentationTheory.Spin.Irreducible

/-!
# Chevalley Spinor Bilinear Forms, Periodicity, and Contragredient Duality

For a commutative ring `K`, polarized quadratic `K`-module `(V, Q)` (`P : SpinPolarizationData Q`),
and finite linearly ordered basis `b : Module.Basis ι K P.W`, `ExteriorAlgebra K P.W` carries
Chevalley's forms `chevalleyRevForm` and `chevalleyStarForm`, satisfying contraction Leibniz rules,
top-degree signs, Clifford transposition, unimodular `IsPerfPair` nondegeneracy over `CommRing K`,
modulo-`4` periodicity, `Pin`/`Spin` invariance, and general-rank full and chiral duality.

## Main declarations

- `ExteriorAlgebra.contractLeft_star_mul`, `ExteriorAlgebra.contractLeft_reverse_mul`,
  `Module.Basis.topIntegral_contractLeft`, `Module.Basis.topIntegral_reverse`,
  `Module.Basis.topIntegral_star`
- `TauCeti.SpinPolarizationData.chevalleyRevForm`, `TauCeti.SpinPolarizationData.chevalleyStarForm`,
  `TauCeti.SpinPolarizationData.isPerfPair_chevalleyRevForm`,
  `TauCeti.SpinPolarizationData.isPerfPair_chevalleyStarForm`,
  `TauCeti.SpinPolarizationData.nonempty_spinRep_equiv_dual`
- `TauCeti.SpinPolarizationData.spinPlusSubrepEquivDualOfEven`,
  `TauCeti.SpinPolarizationData.spinMinusSubrepEquivDualOfEven`,
  `TauCeti.SpinPolarizationData.spinMinusSubrepEquivDualOfOdd`,
  `TauCeti.SpinPolarizationData.spinPlusSubrepEquivDualOfOdd`,
  `TauCeti.SpinPolarizationData.isEmpty_spinPlusSubrep_equiv_dual_of_odd`,
  `TauCeti.SpinPolarizationData.isEmpty_spinMinusSubrep_equiv_dual_of_odd`
-/
public section
open CliffordAlgebra

namespace ExteriorAlgebra
variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
/-- **Graded Leibniz rule for interior contraction against Clifford conjugation**. -/
theorem contractLeft_star_mul (d : Module.Dual K M) (s t : ExteriorAlgebra K M) :
    contractLeft (Q := (0 : QuadraticForm K M)) d (star s * t) =
      reverse s * contractLeft (Q := (0 : QuadraticForm K M)) d t -
        reverse (contractLeft (Q := (0 : QuadraticForm K M)) d s) * t := by
  induction s using CliffordAlgebra.left_induction generalizing t with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add x y hx hy => simp only [star_add, add_mul, map_add, hx, hy]; abel
  | ι_mul x m ih =>
    have hstar : star (CliffordAlgebra.ι (0 : QuadraticForm K M) m * x) * t =
        -(star x * (CliffordAlgebra.ι (0 : QuadraticForm K M) m * t)) := by
      rw [star_mul, star_ι, mul_neg, neg_mul, mul_assoc]
    rw [hstar, map_neg, ih (CliffordAlgebra.ι (0 : QuadraticForm K M) m * t), contractLeft_ι_mul,
      contractLeft_ι_mul]
    simp only [reverse.map_mul, reverse_ι, map_sub, map_smul, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, mul_assoc]; abel

/-- **Graded Leibniz rule for interior contraction against reversal**. -/
theorem contractLeft_reverse_mul (d : Module.Dual K M) (s t : ExteriorAlgebra K M) :
    contractLeft (Q := (0 : QuadraticForm K M)) d (reverse s * t) =
      star s * contractLeft (Q := (0 : QuadraticForm K M)) d t +
        star (contractLeft (Q := (0 : QuadraticForm K M)) d s) * t := by
  have h := contractLeft_star_mul d (involute s) t
  have hs : star (involute s) = reverse s := by rw [star_def, involute_involute]
  have hc : reverse (contractLeft (Q := (0 : QuadraticForm K M)) d (involute s)) =
      -star (contractLeft (Q := (0 : QuadraticForm K M)) d s) := by
    have hinv := congrArg Neg.neg (involute_contractLeft d s); rw [neg_neg] at hinv
    rw [← hinv, map_neg, ← star_def]
  rwa [hs, ← star_def, hc, neg_mul, sub_neg_eq_add] at h
end ExteriorAlgebra

namespace Module.Basis
variable {K M ι : Type*} [CommRing K] [AddCommGroup M] [Module K M]
private lemma reverse_exteriorAlgebra_basis [LinearOrder ι] (b : Module.Basis ι K M)
    (S : Finset ι) : reverse (Q := (0 : QuadraticForm K M)) (b.ExteriorAlgebra S) =
      (-1 : K) ^ S.card.choose 2 • b.ExteriorAlgebra S := by
  rw [b.exteriorAlgebra_eq_prod_map_sort]
  have hortho : (S.sort.map b).Pairwise (0 : QuadraticForm K M).IsOrtho :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ by simp [QuadraticMap.IsOrtho]
  simpa using reverse_prod_map_ι_of_pairwise_isOrtho hortho

private lemma star_exteriorAlgebra_basis [LinearOrder ι] (b : Module.Basis ι K M) (S : Finset ι) :
    star (b.ExteriorAlgebra S) = (-1 : K) ^ (S.card + 1).choose 2 • b.ExteriorAlgebra S := by
  rw [star_def, TauCeti.ExteriorAlgebra.involute_basis, map_smul, reverse_exteriorAlgebra_basis,
    smul_smul, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]

section TopIntegralSigns
variable [Fintype ι] [LinearOrder ι] (b : Module.Basis ι K M)
private lemma topIntegral_comp_eq_smul
    (L : _root_.ExteriorAlgebra K M →ₗ[K] _root_.ExteriorAlgebra K M) (c : Finset ι → K)
    (hL : ∀ S, L (b.ExteriorAlgebra S) = c S • b.ExteriorAlgebra S)
    (ω : _root_.ExteriorAlgebra K M) : b.topIntegral (L ω) = c Finset.univ * b.topIntegral ω := by
  change (b.topIntegral ∘ₗ L) ω = (c Finset.univ • b.topIntegral) ω
  refine LinearMap.congr_fun (b.ExteriorAlgebra.ext fun S ↦ ?_) ω
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, hL S, map_smul]
  by_cases hS : S = Finset.univ; · subst hS; simp
  · rw [b.topIntegral_basis_of_ne hS, mul_zero, mul_zero]

/-- **Top-degree annihilation of interior contractions**: `b.topIntegral` vanishes on `ι_d ω`. -/
@[simp, grind =] theorem topIntegral_contractLeft (d : Module.Dual K M)
    (ω : _root_.ExteriorAlgebra K M) :
    b.topIntegral (contractLeft (Q := (0 : QuadraticForm K M)) d ω) = 0 := by
  change (b.topIntegral ∘ₗ contractLeft (Q := (0 : QuadraticForm K M)) d) ω =
    (0 : _root_.ExteriorAlgebra K M →ₗ[K] K) ω
  refine LinearMap.congr_fun (b.ExteriorAlgebra.ext fun S ↦ ?_) ω
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  have hmem : b.ExteriorAlgebra S ∈ ⋀[K]^S.card M := by
    have h := (b.exteriorPower S.card (⟨S, rfl⟩ : Set.powersetCard ι S.card)).2
    rwa [← _root_.ExteriorAlgebra.basis_eq_coe_basis] at h
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0] at hmem
    rw [TauCeti.ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero d hmem, map_zero]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'; rw [hk] at hmem
    exact b.topIntegral_eq_zero_of_mem_exteriorPower_lt
      (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower d hmem)
      (by have := S.card_le_univ; omega)

/-- **Top-degree sign under grade involution**: `∫_b (involute ω) = (-1)^|ι| * ∫_b ω`. -/
@[simp, grind =] theorem topIntegral_involute (ω : _root_.ExteriorAlgebra K M) :
    b.topIntegral (involute (Q := (0 : QuadraticForm K M)) ω) =
      (-1 : K) ^ Fintype.card ι * b.topIntegral ω := by
  simpa using b.topIntegral_comp_eq_smul (involute (Q := (0 : QuadraticForm K M))).toLinearMap
    (fun S ↦ (-1 : K) ^ S.card) (TauCeti.ExteriorAlgebra.involute_basis b) ω

/-- **Top-degree sign under reversal**: `∫_b (reverse ω) = (-1)^(|ι|.choose 2) * ∫_b ω`. -/
@[simp, grind =] theorem topIntegral_reverse (ω : _root_.ExteriorAlgebra K M) :
    b.topIntegral (reverse (Q := (0 : QuadraticForm K M)) ω) =
      (-1 : K) ^ (Fintype.card ι).choose 2 * b.topIntegral ω := by
  simpa using b.topIntegral_comp_eq_smul (reverse (Q := (0 : QuadraticForm K M)))
    (fun S ↦ (-1 : K) ^ S.card.choose 2) b.reverse_exteriorAlgebra_basis ω

/-- **Top-degree sign under Clifford conjugation** (additive exponent form). -/
theorem topIntegral_star_eq_add (ω : _root_.ExteriorAlgebra K M) : b.topIntegral (star ω) =
    (-1 : K) ^ ((Fintype.card ι).choose 2 + Fintype.card ι) * b.topIntegral ω := by
  rw [star_def, b.topIntegral_reverse, b.topIntegral_involute, ← mul_assoc, ← pow_add]

/-- **Top-degree sign under Clifford conjugation** (`(|ι| + 1).choose 2` exponent form). -/
@[simp, grind =] theorem topIntegral_star (ω : _root_.ExteriorAlgebra K M) :
    b.topIntegral (star ω) = (-1 : K) ^ (Fintype.card ι + 1).choose 2 * b.topIntegral ω := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm, b.topIntegral_star_eq_add]
end TopIntegralSigns
end Module.Basis

namespace TauCeti.SpinPolarizationData
section Definitions
variable {K V ι : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  [Fintype ι] [LinearOrder ι] (b : Module.Basis ι K P.W)
/-- The **Chevalley reverse spinor bilinear form** `β^rev_b` on `ExteriorAlgebra K P.W`. -/
noncomputable def chevalleyRevForm : LinearMap.BilinForm K (ExteriorAlgebra K P.W) :=
  LinearMap.llcomp K _ _ K b.topIntegral ∘ₗ LinearMap.mul K _ ∘ₗ reverse

/-- Defining equation of `TauCeti.SpinPolarizationData.chevalleyRevForm`. -/
theorem chevalleyRevForm_def : P.chevalleyRevForm b =
    LinearMap.llcomp K _ _ K b.topIntegral ∘ₗ LinearMap.mul K _ ∘ₗ reverse := (rfl)

/-- Evaluation formula `P.chevalleyRevForm b s t = b.topIntegral (reverse s * t)`. -/
@[simp, grind =] theorem chevalleyRevForm_apply (s t : ExteriorAlgebra K P.W) :
    P.chevalleyRevForm b s t = b.topIntegral (reverse s * t) := (rfl)

/-- The **Chevalley star spinor bilinear form** `β^⋆_b` on `ExteriorAlgebra K P.W`. -/
noncomputable def chevalleyStarForm : LinearMap.BilinForm K (ExteriorAlgebra K P.W) :=
  (P.chevalleyRevForm b) ∘ₗ involute.toLinearMap

/-- Defining equation of `TauCeti.SpinPolarizationData.chevalleyStarForm`. -/
theorem chevalleyStarForm_def :
    P.chevalleyStarForm b = (P.chevalleyRevForm b) ∘ₗ involute.toLinearMap := (rfl)

/-- Evaluation formula `P.chevalleyStarForm b s t = b.topIntegral (star s * t)`. -/
@[simp, grind =] theorem chevalleyStarForm_apply (s t : ExteriorAlgebra K P.W) :
    P.chevalleyStarForm b s t = b.topIntegral (star s * t) := (rfl)

/-- `chevalleyStarForm` equals `chevalleyRevForm` precomposed on the left with `involute`. -/
theorem chevalleyStarForm_eq_chevalleyRevForm_involute (s t : ExteriorAlgebra K P.W) :
    P.chevalleyStarForm b s t = P.chevalleyRevForm b (involute s) t := (rfl)

/-- **Creation summand adjointness for `chevalleyRevForm`**: `P.wedge x` is self-adjoint. -/
theorem chevalleyRevForm_wedge_left (x : P.W) (s t : ExteriorAlgebra K P.W) :
    P.chevalleyRevForm b (P.wedge x s) t = P.chevalleyRevForm b s (P.wedge x t) := by
  simp only [P.wedge_apply, chevalleyRevForm_apply]
  change b.topIntegral (reverse (CliffordAlgebra.ι _ x * s) * t) =
    b.topIntegral (reverse s * (CliffordAlgebra.ι _ x * t))
  rw [reverse.map_mul, reverse_ι, mul_assoc]

/-- **Creation summand skew-adjointness for `chevalleyStarForm`**: `P.wedge x` is skew-adjoint. -/
theorem chevalleyStarForm_wedge_left (x : P.W) (s t : ExteriorAlgebra K P.W) :
    P.chevalleyStarForm b (P.wedge x s) t = -P.chevalleyStarForm b s (P.wedge x t) := by
  simp only [P.wedge_apply, chevalleyStarForm_apply]
  change b.topIntegral (star (CliffordAlgebra.ι _ x * s) * t) =
    -b.topIntegral (star s * (CliffordAlgebra.ι _ x * t))
  rw [star_mul, star_ι, mul_neg, neg_mul, mul_assoc, map_neg]

/-- **Annihilation summand adjointness for `chevalleyRevForm`**: `P.contract y` is self-adjoint. -/
theorem chevalleyRevForm_contract_left (y : P.W') (s t : ExteriorAlgebra K P.W) :
    P.chevalleyRevForm b (P.contract y s) t = P.chevalleyRevForm b s (P.contract y t) := by
  have h0 := b.topIntegral_contractLeft (P.pairingEquiv y) (star s * t)
  rw [_root_.ExteriorAlgebra.contractLeft_star_mul, map_sub, sub_eq_zero] at h0
  simpa only [P.contract_apply, chevalleyRevForm_apply] using h0.symm

/-- **Annihilation summand skew-adjointness for `chevalleyStarForm`**. -/
theorem chevalleyStarForm_contract_left (y : P.W') (s t : ExteriorAlgebra K P.W) :
    P.chevalleyStarForm b (P.contract y s) t = -P.chevalleyStarForm b s (P.contract y t) := by
  have h0 := b.topIntegral_contractLeft (P.pairingEquiv y) (reverse s * t)
  rw [_root_.ExteriorAlgebra.contractLeft_reverse_mul, map_add, add_comm] at h0
  exact eq_neg_of_add_eq_zero_left
    (by simpa only [P.contract_apply, chevalleyStarForm_apply] using h0)

/-- **Orthogonal-line transposition for `chevalleyRevForm`** with sign `(-1) ^ Fintype.card ι`. -/
theorem chevalleyRevForm_lineOperator_left (z : P.line) (s t : ExteriorAlgebra K P.W) :
    P.chevalleyRevForm b (P.lineOperator z s) t =
      (-1 : K) ^ Fintype.card ι * P.chevalleyRevForm b s (P.lineOperator z t) := by
  simp only [P.lineOperator_apply, map_smul, LinearMap.smul_apply, chevalleyRevForm_apply,
    smul_eq_mul]
  have hinv : reverse (involute s) * t = involute (reverse s * involute t) := by
    rw [map_mul, involute_involute, reverse_involute]
  rw [hinv, b.topIntegral_involute]; ring

/-- **Orthogonal-line transposition for `chevalleyStarForm`** with sign `(-1) ^ Fintype.card ι`. -/
theorem chevalleyStarForm_lineOperator_left (z : P.line) (s t : ExteriorAlgebra K P.W) :
    P.chevalleyStarForm b (P.lineOperator z s) t =
      (-1 : K) ^ Fintype.card ι * P.chevalleyStarForm b s (P.lineOperator z t) := by
  rw [chevalleyStarForm_eq_chevalleyRevForm_involute,
    chevalleyStarForm_eq_chevalleyRevForm_involute, P.lineOperator_apply, map_smul,
    involute_involute, ← P.chevalleyRevForm_lineOperator_left b z (involute s) t,
    P.lineOperator_apply, involute_involute]

private lemma cliffordOperator_transp {B : LinearMap.BilinForm K (ExteriorAlgebra K P.W)} {ε : K}
    (hw : ∀ x s t, B (P.wedge x s) t = ε * B s (P.wedge x t))
    (hc : ∀ y s t, B (P.contract y s) t = ε * B s (P.contract y t))
    (hl : ∀ z s t, B (P.lineOperator z s) t = ε * B s (P.lineOperator z t))
    (v : V) (s t : ExteriorAlgebra K P.W) :
    B (P.cliffordOperator v s) t = ε * B s (P.cliffordOperator v t) := by
  obtain ⟨⟨⟨x, y⟩, z⟩, rfl⟩ := P.decompositionEquiv.surjective v
  simp only [P.decompositionEquiv_apply, map_add, P.cliffordOperator_coe_W,
    P.cliffordOperator_coe_W', P.cliffordOperator_coe_line, LinearMap.add_apply, hw, hc, hl]; ring

private lemma line_zero_of_bot (hline : P.line = ⊥) (z : P.line) : z = 0 :=
  Subtype.ext ((Submodule.mem_bot K).mp (hline ▸ z.2))

/-- **Global Clifford reversal transposition for `chevalleyRevForm`** (`P.line = ⊥` or even). -/
theorem chevalleyRevForm_spinAction_left (h : P.line = ⊥ ∨ Even (Fintype.card ι))
    (a : CliffordAlgebra Q) (s t : ExteriorAlgebra K P.W) :
    P.chevalleyRevForm b (spinAction Q P a s) t =
      P.chevalleyRevForm b s (spinAction Q P (reverse a) t) := by
  induction a using CliffordAlgebra.induction generalizing s t with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | ι v =>
    rw [spinAction_ι, reverse_ι, spinAction_ι]
    have hv := cliffordOperator_transp P (B := P.chevalleyRevForm b) (ε := 1)
      (fun x s t ↦ by rw [one_mul]; exact P.chevalleyRevForm_wedge_left b x s t)
      (fun y s t ↦ by rw [one_mul]; exact P.chevalleyRevForm_contract_left b y s t)
      (fun z s t ↦ by rcases h with hL | he; · rw [line_zero_of_bot P hL z]; simp
                      · rw [P.chevalleyRevForm_lineOperator_left, he.neg_one_pow]) v s t
    rwa [one_mul] at hv
  | mul a₁ a₂ ih₁ ih₂ =>
    rw [map_mul, mul_apply_eq_comp, ih₁, ih₂, reverse.map_mul, map_mul, mul_apply_eq_comp]
  | add a₁ a₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]

/-- Global Clifford reversal transposition for `chevalleyRevForm` when `P.line = ⊥`. -/
theorem chevalleyRevForm_spinAction_left_of_line_eq_bot (hline : P.line = ⊥)
    (a : CliffordAlgebra Q) (s t : ExteriorAlgebra K P.W) :
    P.chevalleyRevForm b (spinAction Q P a s) t =
      P.chevalleyRevForm b s (spinAction Q P (reverse a) t) :=
  P.chevalleyRevForm_spinAction_left b (Or.inl hline) a s t

/-- Global Clifford reversal transposition for `chevalleyRevForm` when `Fintype.card ι` is even. -/
theorem chevalleyRevForm_spinAction_left_of_even (heven : Even (Fintype.card ι))
    (a : CliffordAlgebra Q) (s t : ExteriorAlgebra K P.W) :
    P.chevalleyRevForm b (spinAction Q P a s) t =
      P.chevalleyRevForm b s (spinAction Q P (reverse a) t) :=
  P.chevalleyRevForm_spinAction_left b (Or.inr heven) a s t

/-- **Global Clifford star transposition for `chevalleyStarForm`** (`P.line = ⊥` or odd). -/
theorem chevalleyStarForm_spinAction_left (h : P.line = ⊥ ∨ Odd (Fintype.card ι))
    (a : CliffordAlgebra Q) (s t : ExteriorAlgebra K P.W) :
    P.chevalleyStarForm b (spinAction Q P a s) t =
      P.chevalleyStarForm b s (spinAction Q P (star a) t) := by
  induction a using CliffordAlgebra.induction generalizing s t with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | ι v =>
    rw [spinAction_ι, star_ι, map_neg, LinearMap.neg_apply, map_neg, spinAction_ι]
    have hv := cliffordOperator_transp P (B := P.chevalleyStarForm b) (ε := -1)
      (fun x s t ↦ by rw [neg_one_mul]; exact P.chevalleyStarForm_wedge_left b x s t)
      (fun y s t ↦ by rw [neg_one_mul]; exact P.chevalleyStarForm_contract_left b y s t)
      (fun z s t ↦ by rcases h with hL | ho; · rw [line_zero_of_bot P hL z]; simp
                      · rw [P.chevalleyStarForm_lineOperator_left, ho.neg_one_pow]) v s t
    rwa [neg_one_mul] at hv
  | mul a₁ a₂ ih₁ ih₂ =>
    rw [map_mul, mul_apply_eq_comp, ih₁, ih₂, star_mul, map_mul, mul_apply_eq_comp]
  | add a₁ a₂ ih₁ ih₂ => simp only [star_add, map_add, LinearMap.add_apply, ih₁, ih₂]

/-- Global Clifford star transposition for `chevalleyStarForm` when `P.line = ⊥`. -/
theorem chevalleyStarForm_spinAction_left_of_line_eq_bot (hline : P.line = ⊥)
    (a : CliffordAlgebra Q) (s t : ExteriorAlgebra K P.W) :
    P.chevalleyStarForm b (spinAction Q P a s) t =
      P.chevalleyStarForm b s (spinAction Q P (star a) t) :=
  P.chevalleyStarForm_spinAction_left b (Or.inl hline) a s t

/-- Global Clifford star transposition for `chevalleyStarForm` when `Fintype.card ι` is odd. -/
theorem chevalleyStarForm_spinAction_left_of_odd (hodd : Odd (Fintype.card ι))
    (a : CliffordAlgebra Q) (s t : ExteriorAlgebra K P.W) :
    P.chevalleyStarForm b (spinAction Q P a s) t =
      P.chevalleyStarForm b s (spinAction Q P (star a) t) :=
  P.chevalleyStarForm_spinAction_left b (Or.inr hodd) a s t

/-- **Pin invariance of `chevalleyStarForm`** when `P.line = ⊥` or `Fintype.card ι` is odd. -/
theorem isInvariantForm_pinRep_chevalleyStarForm (h : P.line = ⊥ ∨ Odd (Fintype.card ι)) :
    TauCeti.Representation.IsInvariantForm (pinRep Q P) (P.chevalleyStarForm b) := by
  rw [TauCeti.Representation.isInvariantForm_iff]; intro g s t
  rw [pinRep_apply, P.chevalleyStarForm_spinAction_left b h, ← mul_apply_eq_comp, ← map_mul,
    pinGroup.coe_star_mul_self g, map_one, one_apply_eq_self]

/-- **Spin invariance of `chevalleyStarForm`** when `P.line = ⊥` or `Fintype.card ι` is odd. -/
theorem isInvariantForm_spinRep_chevalleyStarForm (h : P.line = ⊥ ∨ Odd (Fintype.card ι)) :
    TauCeti.Representation.IsInvariantForm (spinRep Q P) (P.chevalleyStarForm b) := by
  rw [TauCeti.Representation.isInvariantForm_iff]; intro g s t
  simpa only [pinRep_apply, spinRep_apply, coe_spinToPin_apply] using
    (P.isInvariantForm_pinRep_chevalleyStarForm b h).apply (spinToPin Q g) s t

/-- **Spin invariance of `chevalleyRevForm`** when `P.line = ⊥` or `Fintype.card ι` is even. -/
theorem isInvariantForm_spinRep_chevalleyRevForm (h : P.line = ⊥ ∨ Even (Fintype.card ι)) :
    TauCeti.Representation.IsInvariantForm (spinRep Q P) (P.chevalleyRevForm b) := by
  rw [TauCeti.Representation.isInvariantForm_iff]; intro g s t
  have hrev : reverse (g : CliffordAlgebra Q) = star (g : CliffordAlgebra Q) := by
    rw [star_def, spinGroup.involute_eq g.2]
  rw [spinRep_apply, P.chevalleyRevForm_spinAction_left b h, ← mul_apply_eq_comp, ← map_mul,
    hrev, spinGroup.coe_star_mul_self g, map_one, one_apply_eq_self]

private lemma sign_smul_topIntegral_compl_sq (k : ℕ) (S : Finset ι) :
    (b.topIntegral (((-1 : K) ^ k • b.ExteriorAlgebra S) * b.ExteriorAlgebra Sᶜ)) ^ 2 = 1 := by
  rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq,
    one_pow, one_mul, b.topIntegral_basis_mul_compl_sq]

/-- **Off-complement vanishing of `chevalleyRevForm`** on exterior basis vectors. -/
theorem chevalleyRevForm_basis_eq_zero_of_ne_compl {S T : Finset ι} (hT : T ≠ Sᶜ) :
    P.chevalleyRevForm b (b.ExteriorAlgebra S) (b.ExteriorAlgebra T) = 0 := by
  rw [chevalleyRevForm_apply, b.reverse_exteriorAlgebra_basis, smul_mul_assoc, map_smul,
    b.topIntegral_basis_mul_eq_zero_of_ne_compl hT, smul_zero]

/-- **Off-complement vanishing of `chevalleyStarForm`** on exterior basis vectors. -/
theorem chevalleyStarForm_basis_eq_zero_of_ne_compl {S T : Finset ι} (hT : T ≠ Sᶜ) :
    P.chevalleyStarForm b (b.ExteriorAlgebra S) (b.ExteriorAlgebra T) = 0 := by
  rw [chevalleyStarForm_apply, b.star_exteriorAlgebra_basis, smul_mul_assoc, map_smul,
    b.topIntegral_basis_mul_eq_zero_of_ne_compl hT, smul_zero]

/-- **Unimodular complementary square of `chevalleyRevForm`** on exterior basis vectors. -/
theorem chevalleyRevForm_basis_compl_sq (S : Finset ι) :
    (P.chevalleyRevForm b (b.ExteriorAlgebra S) (b.ExteriorAlgebra Sᶜ)) ^ 2 = 1 := by
  rw [chevalleyRevForm_apply, b.reverse_exteriorAlgebra_basis]
  exact sign_smul_topIntegral_compl_sq P b _ S

/-- **Unimodular complementary square of `chevalleyStarForm`** on exterior basis vectors. -/
theorem chevalleyStarForm_basis_compl_sq (S : Finset ι) :
    (P.chevalleyStarForm b (b.ExteriorAlgebra S) (b.ExteriorAlgebra Sᶜ)) ^ 2 = 1 := by
  rw [chevalleyStarForm_apply, b.star_exteriorAlgebra_basis]
  exact sign_smul_topIntegral_compl_sq P b _ S

private lemma isPerfPair_of_antidiagonal_basis
    (B : LinearMap.BilinForm K (ExteriorAlgebra K P.W))
    (hoff : ∀ S T : Finset ι, T ≠ Sᶜ → B (b.ExteriorAlgebra S) (b.ExteriorAlgebra T) = 0)
    (hsq : ∀ S : Finset ι, (B (b.ExteriorAlgebra S) (b.ExteriorAlgebra Sᶜ)) ^ 2 = 1) :
    B.IsPerfPair := by
  have aux : ∀ (C : LinearMap.BilinForm K (ExteriorAlgebra K P.W)),
      (∀ S T : Finset ι, T ≠ Sᶜ → C (b.ExteriorAlgebra S) (b.ExteriorAlgebra T) = 0) →
      (∀ S : Finset ι, (C (b.ExteriorAlgebra S) (b.ExteriorAlgebra Sᶜ)) ^ 2 = 1) →
      Function.Bijective C := by intro C hC_off hC_sq; classical
    let invMap : Module.Dual K (ExteriorAlgebra K P.W) →ₗ[K] ExteriorAlgebra K P.W :=
      b.ExteriorAlgebra.dualBasis.constr K fun S ↦
        C (b.ExteriorAlgebra Sᶜ) (b.ExteriorAlgebra S) • b.ExteriorAlgebra Sᶜ
    have hCe (S : Finset ι) : C (b.ExteriorAlgebra S) =
        C (b.ExteriorAlgebra S) (b.ExteriorAlgebra Sᶜ) • b.ExteriorAlgebra.dualBasis Sᶜ := by
      refine b.ExteriorAlgebra.ext fun T ↦ ?_
      rw [LinearMap.smul_apply, smul_eq_mul, b.ExteriorAlgebra.dualBasis_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hT : T = Sᶜ; · subst hT; simp
      · rw [hC_off S T hT, ite_eq_right hT, mul_zero]
    have hcomp_left : invMap ∘ₗ C = LinearMap.id := by
      refine b.ExteriorAlgebra.ext fun S ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.id_apply, hCe S, map_smul]
      change C (b.ExteriorAlgebra S) (b.ExteriorAlgebra Sᶜ) •
        invMap (b.ExteriorAlgebra.dualBasis Sᶜ) = b.ExteriorAlgebra S
      simp only [invMap, Module.Basis.constr_basis, compl_compl, smul_smul, ← sq, hC_sq S, one_smul]
    have hcomp_right : C ∘ₗ invMap = LinearMap.id := by
      refine b.ExteriorAlgebra.dualBasis.ext fun S ↦ ?_
      set c : K := C (b.ExteriorAlgebra Sᶜ) (b.ExteriorAlgebra S)
      have hinvS : invMap (b.ExteriorAlgebra.dualBasis S) = c • b.ExteriorAlgebra Sᶜ :=
        b.ExteriorAlgebra.dualBasis.constr_basis K _ S
      have hCe_compl : C (b.ExteriorAlgebra Sᶜ) = c • b.ExteriorAlgebra.dualBasis S := by
        simpa [c, compl_compl] using hCe Sᶜ
      have hsq_compl : c ^ 2 = 1 := by simpa [c, compl_compl] using hC_sq Sᶜ
      have hmap : C (c • b.ExteriorAlgebra Sᶜ) = c • C (b.ExteriorAlgebra Sᶜ) :=
        LinearMap.ext fun _ ↦ by simp
      rw [LinearMap.comp_apply, LinearMap.id_apply, hinvS, hmap, hCe_compl, smul_smul, ← sq,
        hsq_compl, one_smul]
    exact Function.bijective_iff_has_inverse.mpr
      ⟨invMap, LinearMap.congr_fun hcomp_left, LinearMap.congr_fun hcomp_right⟩
  refine ⟨aux B hoff hsq, aux B.flip (fun S T hT ↦ hoff T S fun h ↦ hT (by rw [h, compl_compl]))
    (fun S ↦ by simpa [LinearMap.flip_apply, compl_compl] using hsq Sᶜ)⟩

/-- **Unconditional perfect-pairing nondegeneracy of `chevalleyRevForm`**. -/
instance isPerfPair_chevalleyRevForm : (P.chevalleyRevForm b).IsPerfPair :=
  isPerfPair_of_antidiagonal_basis P b _ (fun _ _ ↦ P.chevalleyRevForm_basis_eq_zero_of_ne_compl b)
    (P.chevalleyRevForm_basis_compl_sq b)

/-- **Unconditional perfect-pairing nondegeneracy of `chevalleyStarForm`**. -/
instance isPerfPair_chevalleyStarForm : (P.chevalleyStarForm b).IsPerfPair :=
  isPerfPair_of_antidiagonal_basis P b _ (fun _ _ ↦ P.chevalleyStarForm_basis_eq_zero_of_ne_compl b)
    (P.chevalleyStarForm_basis_compl_sq b)

/-- **Argument-exchange sign law for `chevalleyRevForm`**. -/
theorem chevalleyRevForm_swap (s t : ExteriorAlgebra K P.W) : P.chevalleyRevForm b t s =
    (-1 : K) ^ (Fintype.card ι).choose 2 * P.chevalleyRevForm b s t := by
  have htop := b.topIntegral_reverse (reverse (Q := (0 : QuadraticForm K P.W)) s * t)
  rwa [reverse.map_mul, reverse_reverse] at htop

/-- **Argument-exchange sign law for `chevalleyStarForm`**. -/
theorem chevalleyStarForm_swap (s t : ExteriorAlgebra K P.W) : P.chevalleyStarForm b t s =
    (-1 : K) ^ (Fintype.card ι + 1).choose 2 * P.chevalleyStarForm b s t := by
  have htop := b.topIntegral_star (star s * t); rwa [star_mul, star_star] at htop

private lemma isAlt_of_neg_swap {M : Type*} [AddCommGroup M] [Module K M] [Invertible (2 : K)]
    {B : LinearMap.BilinForm K M} (hneg : ∀ s t, B t s = -B s t) : B.IsAlt := fun s ↦ by
  have htwo : (2 : K) * B s s = 0 := by linear_combination hneg s s
  simpa using congrArg ((⅟(2 : K)) * ·) htwo

/-- `P.chevalleyRevForm b` is symmetric whenever `(Fintype.card ι).choose 2` is even. -/
theorem isSymm_chevalleyRevForm_of_even_choose_two (heven : Even ((Fintype.card ι).choose 2)) :
    (P.chevalleyRevForm b).IsSymm :=
  ⟨fun s t ↦ by rw [P.chevalleyRevForm_swap b t s, heven.neg_one_pow, one_mul]⟩

/-- `P.chevalleyRevForm b` is skew-symmetric whenever `(Fintype.card ι).choose 2` is odd. -/
theorem neg_chevalleyRevForm_of_odd_choose_two (hodd : Odd ((Fintype.card ι).choose 2))
    (s t : ExteriorAlgebra K P.W) : P.chevalleyRevForm b t s = -P.chevalleyRevForm b s t := by
  rw [P.chevalleyRevForm_swap b s t, hodd.neg_one_pow, neg_one_mul]

/-- `P.chevalleyRevForm b` is alternating when `2` is invertible and `|ι|.choose 2` is odd. -/
theorem isAlt_chevalleyRevForm_of_odd_choose_two [Invertible (2 : K)]
    (hodd : Odd ((Fintype.card ι).choose 2)) : (P.chevalleyRevForm b).IsAlt :=
  isAlt_of_neg_swap (P.neg_chevalleyRevForm_of_odd_choose_two b hodd)

/-- `P.chevalleyStarForm b` is symmetric whenever `(Fintype.card ι + 1).choose 2` is even. -/
theorem isSymm_chevalleyStarForm_of_even_choose_two
    (heven : Even ((Fintype.card ι + 1).choose 2)) : (P.chevalleyStarForm b).IsSymm :=
  ⟨fun s t ↦ by rw [P.chevalleyStarForm_swap b t s, heven.neg_one_pow, one_mul]⟩

/-- `P.chevalleyStarForm b` is skew-symmetric whenever `(Fintype.card ι + 1).choose 2` is odd. -/
theorem neg_chevalleyStarForm_of_odd_choose_two (hodd : Odd ((Fintype.card ι + 1).choose 2))
    (s t : ExteriorAlgebra K P.W) : P.chevalleyStarForm b t s = -P.chevalleyStarForm b s t := by
  rw [P.chevalleyStarForm_swap b s t, hodd.neg_one_pow, neg_one_mul]

/-- `P.chevalleyStarForm b` is alternating when `2` is invertible and `(|ι|+1).choose 2` is odd. -/
theorem isAlt_chevalleyStarForm_of_odd_choose_two [Invertible (2 : K)]
    (hodd : Odd ((Fintype.card ι + 1).choose 2)) : (P.chevalleyStarForm b).IsAlt :=
  isAlt_of_neg_swap (P.neg_chevalleyStarForm_of_odd_choose_two b hodd)

/-- **Explicit Spin contragredient self-duality via `chevalleyRevForm`** (`P.line = ⊥` or even). -/
noncomputable def spinRepEquivDualOfEven (h : P.line = ⊥ ∨ Even (Fintype.card ι)) :
    (spinRep Q P).Equiv (spinRep Q P).dual :=
  PaperLib.Representation.IsInvariantForm.equivDualOfIsPerfPair
    (P.isInvariantForm_spinRep_chevalleyRevForm b h)

/-- Evaluation of `P.spinRepEquivDualOfEven b h` recovers `P.chevalleyRevForm b`. -/
@[simp, grind =] theorem spinRepEquivDualOfEven_apply (h : P.line = ⊥ ∨ Even (Fintype.card ι))
    (s t : ExteriorAlgebra K P.W) : P.spinRepEquivDualOfEven b h s t = P.chevalleyRevForm b s t :=
  PaperLib.Representation.IsInvariantForm.equivDualOfIsPerfPair_apply _ s t

/-- **Explicit Spin contragredient self-duality via `chevalleyStarForm`** (`P.line = ⊥` or odd). -/
noncomputable def spinRepEquivDualOfOdd (h : P.line = ⊥ ∨ Odd (Fintype.card ι)) :
    (spinRep Q P).Equiv (spinRep Q P).dual :=
  PaperLib.Representation.IsInvariantForm.equivDualOfIsPerfPair
    (P.isInvariantForm_spinRep_chevalleyStarForm b h)

/-- Evaluation of `P.spinRepEquivDualOfOdd b h` recovers `P.chevalleyStarForm b`. -/
@[simp, grind =] theorem spinRepEquivDualOfOdd_apply (h : P.line = ⊥ ∨ Odd (Fintype.card ι))
    (s t : ExteriorAlgebra K P.W) : P.spinRepEquivDualOfOdd b h s t = P.chevalleyStarForm b s t :=
  PaperLib.Representation.IsInvariantForm.equivDualOfIsPerfPair_apply _ s t
end Definitions

/-- **All-rank Spin self-duality** over any commutative ring `K` on a finite ordered basis. -/
theorem nonempty_spinRep_equiv_dual {K V ι : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (P : SpinPolarizationData Q) [Finite ι] [LinearOrder ι]
    (b : Module.Basis ι K P.W) : Nonempty ((spinRep Q P).Equiv (spinRep Q P).dual) := by
  cases nonempty_fintype ι
  exact (Nat.even_or_odd (Fintype.card ι)).elim (fun h ↦ ⟨P.spinRepEquivDualOfEven b (Or.inr h)⟩)
    fun h ↦ ⟨P.spinRepEquivDualOfOdd b (Or.inr h)⟩

section ModFourPeriodicity
private lemma mod_four_zero_or_one_iff_even_choose_two (r : ℕ) :
    (r % 4 = 0 ∨ r % 4 = 1) ↔ Even (r.choose 2) := by
  suffices ∀ n : ℕ, (n % 4 = 0 ∨ n % 4 = 1) ↔ n.choose 2 % 2 = 0 by rw [Nat.even_iff, this]
  intro n; induction n with
  | zero => decide
  | succ k ih =>
    have hstep : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [hstep]; omega

/-- **Modulo-`4` characterization of `r.choose 2` parity**. -/
theorem card_mod_four_eq_zero_or_one_iff_even_choose_two (ι : Type*) [Fintype ι] :
    (Fintype.card ι % 4 = 0 ∨ Fintype.card ι % 4 = 1) ↔ Even ((Fintype.card ι).choose 2) :=
  mod_four_zero_or_one_iff_even_choose_two (Fintype.card ι)

/-- **Modulo-`4` characterization of `(r + 1).choose 2` parity**. -/
theorem card_mod_four_eq_zero_or_three_iff_even_succ_choose_two (ι : Type*) [Fintype ι] :
    (Fintype.card ι % 4 = 0 ∨ Fintype.card ι % 4 = 3) ↔ Even ((Fintype.card ι + 1).choose 2) := by
  rw [← mod_four_zero_or_one_iff_even_choose_two (Fintype.card ι + 1)]; omega
end ModFourPeriodicity

section ChiralDuality
private lemma isPerfPair_compl₁₂_of_isCompl {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    (B : LinearMap.BilinForm R E) [B.IsPerfPair] {U₁ U₂ V₁ V₂ : Submodule R E}
    (hU : IsCompl U₁ U₂) (hV : IsCompl V₁ V₂)
    (h₁₂ : ∀ u ∈ U₁, ∀ v ∈ V₂, B u v = 0) (h₂₁ : ∀ u ∈ U₂, ∀ v ∈ V₁, B u v = 0) :
    (B.compl₁₂ U₁.subtype V₁.subtype).IsPerfPair := by
  have aux : ∀ (C : LinearMap.BilinForm R E) [C.IsPerfPair] {A₁ A₂ B₁ B₂ : Submodule R E},
      IsCompl A₁ A₂ → IsCompl B₁ B₂ → (∀ a ∈ A₁, ∀ b ∈ B₂, C a b = 0) →
      (∀ a ∈ A₂, ∀ b ∈ B₁, C a b = 0) → Function.Bijective (C.compl₁₂ A₁.subtype B₁.subtype) := by
    intro C _ A₁ A₂ B₁ B₂ hA hB hAB hBA; let q₁ := B₁.projectionOnto B₂ hB
    refine ⟨fun u₁ u₂ hu ↦ Subtype.ext (sub_eq_zero.mp ?_), fun φ ↦ ?_⟩
    · refine C.toPerfPair.injective (LinearMap.ext fun y ↦ ?_)
      obtain ⟨b₁, hb₁, b₂, hb₂, hy⟩ :=
        Submodule.mem_sup.mp (hB.sup_eq_top ▸ Submodule.mem_top : y ∈ B₁ ⊔ B₂)
      have hsub1 : C (u₁ - u₂ : E) b₁ = 0 := by
        simpa [sub_eq_zero] using LinearMap.congr_fun hu ⟨b₁, hb₁⟩
      rw [LinearMap.toPerfPair_apply, map_zero, LinearMap.zero_apply, ← hy, map_add, hsub1,
        hAB _ (sub_mem u₁.2 u₂.2) b₂ hb₂, add_zero]
    · set x : E := C.toPerfPair.symm (φ ∘ₗ q₁)
      obtain ⟨a₁, ha₁, a₂, ha₂, hx⟩ :=
        Submodule.mem_sup.mp (hA.sup_eq_top ▸ Submodule.mem_top : x ∈ A₁ ⊔ A₂)
      refine ⟨⟨a₁, ha₁⟩, LinearMap.ext fun b₁ ↦ ?_⟩
      have hCx : C x b₁ = φ b₁ := by
        have h := LinearMap.congr_fun (C.apply_symm_toPerfPair_self (φ ∘ₗ q₁)) (b₁ : E)
        rwa [LinearMap.comp_apply, Submodule.projectionOnto_apply_left hB b₁] at h
      rwa [← hx, map_add, LinearMap.add_apply, hBA a₂ ha₂ b₁ b₁.2, add_zero] at hCx
  have hflip : (LinearMap.flip B).IsPerfPair := LinearMap.IsPerfPair.flip ‹_›
  have hflip_eq : (B.compl₁₂ U₁.subtype V₁.subtype).flip =
      (LinearMap.flip B).compl₁₂ V₁.subtype U₁.subtype := by ext v u; rfl
  exact ⟨aux B hU hV h₁₂ h₂₁, hflip_eq ▸ aux (LinearMap.flip B) hV hU
    (fun v hv u hu ↦ h₂₁ u hu v hv) (fun v hv u hu ↦ h₁₂ u hu v hv)⟩
variable {K V ι : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  [Fintype ι] [LinearOrder ι] (b : Module.Basis ι K P.W)
private lemma evenOdd_vanish_of_antidiagonal (B : LinearMap.BilinForm K (ExteriorAlgebra K P.W))
    (hB : ∀ S T : Finset ι, T ≠ Sᶜ → B (b.ExteriorAlgebra S) (b.ExteriorAlgebra T) = 0)
    {i j : ZMod 2} (hcard : (Fintype.card ι : ZMod 2) ≠ i + j) {s t : ExteriorAlgebra K P.W}
    (hs : s ∈ evenOdd (0 : QuadraticForm K P.W) i)
    (ht : t ∈ evenOdd (0 : QuadraticForm K P.W) j) : B s t = 0 := by
  classical
  rw [← b.ExteriorAlgebra.sum_repr s, ← b.ExteriorAlgebra.sum_repr t, map_sum (B _)]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  rw [map_sum B, LinearMap.sum_apply]; refine Finset.sum_eq_zero fun S _ ↦ ?_
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases hcS : b.ExteriorAlgebra.repr s S = 0; · simp [hcS]
  by_cases hcT : b.ExteriorAlgebra.repr t T = 0; · simp [hcT]
  have hSi : (S.card : ZMod 2) = i :=
    by_contra fun hne ↦ hcS ((b.mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero.mp hs) S hne)
  have hTj : (T.card : ZMod 2) = j :=
    by_contra fun hne ↦ hcT ((b.mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero.mp ht) T hne)
  rw [hB S T (fun h ↦ hcard (by rw [← S.card_add_card_compl, Nat.cast_add, hSi, ← h, hTj])),
    mul_zero, mul_zero]

private lemma chiral_vanish_of_even (heven : Even (Fintype.card ι))
    (B : LinearMap.BilinForm K (ExteriorAlgebra K P.W))
    (hB : ∀ S T : Finset ι, T ≠ Sᶜ → B (b.ExteriorAlgebra S) (b.ExteriorAlgebra T) = 0) :
    (∀ s ∈ spinPlus Q P, ∀ t ∈ spinMinus Q P, B s t = 0) ∧
      (∀ s ∈ spinMinus Q P, ∀ t ∈ spinPlus Q P, B s t = 0) := by
  have hz : (Fintype.card ι : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr heven
  exact ⟨fun _ hs _ ht ↦ evenOdd_vanish_of_antidiagonal P b B hB (by rw [hz]; decide)
      ((mem_spinPlus P).mp hs) ((mem_spinMinus P).mp ht),
    fun _ hs _ ht ↦ evenOdd_vanish_of_antidiagonal P b B hB (by rw [hz]; decide)
      ((mem_spinMinus P).mp hs) ((mem_spinPlus P).mp ht)⟩

/-- When `Fintype.card ι` is even, `P.chevalleyRevForm b` vanishes on `spinPlus × spinMinus`. -/
theorem chevalleyRevForm_eq_zero_of_even_of_mem_spinPlus_of_mem_spinMinus
    (heven : Even (Fintype.card ι)) {s t : ExteriorAlgebra K P.W} (hs : s ∈ spinPlus Q P)
    (ht : t ∈ spinMinus Q P) : P.chevalleyRevForm b s t = 0 :=
  (chiral_vanish_of_even P b heven _ (fun _ _ ↦ P.chevalleyRevForm_basis_eq_zero_of_ne_compl b)).1
    s hs t ht

/-- When `Fintype.card ι` is even, `P.chevalleyRevForm b` vanishes on `spinMinus × spinPlus`. -/
theorem chevalleyRevForm_eq_zero_of_even_of_mem_spinMinus_of_mem_spinPlus
    (heven : Even (Fintype.card ι)) {s t : ExteriorAlgebra K P.W} (hs : s ∈ spinMinus Q P)
    (ht : t ∈ spinPlus Q P) : P.chevalleyRevForm b s t = 0 :=
  (chiral_vanish_of_even P b heven _ (fun _ _ ↦ P.chevalleyRevForm_basis_eq_zero_of_ne_compl b)).2
    s hs t ht

/-- When `Fintype.card ι` is even, `P.chevalleyStarForm b` vanishes on `spinPlus × spinMinus`. -/
theorem chevalleyStarForm_eq_zero_of_even_of_mem_spinPlus_of_mem_spinMinus
    (heven : Even (Fintype.card ι)) {s t : ExteriorAlgebra K P.W} (hs : s ∈ spinPlus Q P)
    (ht : t ∈ spinMinus Q P) : P.chevalleyStarForm b s t = 0 :=
  (chiral_vanish_of_even P b heven _ (fun _ _ ↦ P.chevalleyStarForm_basis_eq_zero_of_ne_compl b)).1
    s hs t ht

/-- When `Fintype.card ι` is even, `P.chevalleyStarForm b` vanishes on `spinMinus × spinPlus`. -/
theorem chevalleyStarForm_eq_zero_of_even_of_mem_spinMinus_of_mem_spinPlus
    (heven : Even (Fintype.card ι)) {s t : ExteriorAlgebra K P.W} (hs : s ∈ spinMinus Q P)
    (ht : t ∈ spinPlus Q P) : P.chevalleyStarForm b s t = 0 :=
  (chiral_vanish_of_even P b heven _ (fun _ _ ↦ P.chevalleyStarForm_basis_eq_zero_of_ne_compl b)).2
    s hs t ht

private lemma isPerfPair_diag_of_antidiagonal (heven : Even (Fintype.card ι))
    (B : LinearMap.BilinForm K (ExteriorAlgebra K P.W)) [B.IsPerfPair]
    (hB : ∀ S T : Finset ι, T ≠ Sᶜ → B (b.ExteriorAlgebra S) (b.ExteriorAlgebra T) = 0) :
    (B.restrict (spinPlus Q P)).IsPerfPair ∧ (B.restrict (spinMinus Q P)).IsPerfPair := by
  obtain ⟨hpm, hmp⟩ := chiral_vanish_of_even P b heven B hB
  rw [LinearMap.BilinForm.restrict_eq_compl₁₂, LinearMap.BilinForm.restrict_eq_compl₁₂]
  exact ⟨isPerfPair_compl₁₂_of_isCompl B (isCompl_spinPlus_spinMinus P)
      (isCompl_spinPlus_spinMinus P) hpm hmp,
    isPerfPair_compl₁₂_of_isCompl B (isCompl_spinPlus_spinMinus P).symm
      (isCompl_spinPlus_spinMinus P).symm hmp hpm⟩

/-- `(P.chevalleyRevForm b).restrict (spinPlus Q P)` is perfect when `|ι|` is even. -/
theorem isPerfPair_restrict_spinPlus_chevalleyRevForm (heven : Even (Fintype.card ι)) :
    ((P.chevalleyRevForm b).restrict (spinPlus Q P)).IsPerfPair :=
  (isPerfPair_diag_of_antidiagonal P b heven _ fun _ _ ↦
    P.chevalleyRevForm_basis_eq_zero_of_ne_compl b).1

/-- `(P.chevalleyRevForm b).restrict (spinMinus Q P)` is perfect when `|ι|` is even. -/
theorem isPerfPair_restrict_spinMinus_chevalleyRevForm (heven : Even (Fintype.card ι)) :
    ((P.chevalleyRevForm b).restrict (spinMinus Q P)).IsPerfPair :=
  (isPerfPair_diag_of_antidiagonal P b heven _ fun _ _ ↦
    P.chevalleyRevForm_basis_eq_zero_of_ne_compl b).2

/-- `(P.chevalleyStarForm b).restrict (spinPlus Q P)` is perfect when `|ι|` is even. -/
theorem isPerfPair_restrict_spinPlus_chevalleyStarForm (heven : Even (Fintype.card ι)) :
    ((P.chevalleyStarForm b).restrict (spinPlus Q P)).IsPerfPair :=
  (isPerfPair_diag_of_antidiagonal P b heven _ fun _ _ ↦
    P.chevalleyStarForm_basis_eq_zero_of_ne_compl b).1

/-- `(P.chevalleyStarForm b).restrict (spinMinus Q P)` is perfect when `|ι|` is even. -/
theorem isPerfPair_restrict_spinMinus_chevalleyStarForm (heven : Even (Fintype.card ι)) :
    ((P.chevalleyStarForm b).restrict (spinMinus Q P)).IsPerfPair :=
  (isPerfPair_diag_of_antidiagonal P b heven _ fun _ _ ↦
    P.chevalleyStarForm_basis_eq_zero_of_ne_compl b).2

/-- `(P.chevalleyRevForm b).restrict (spinPlusSubrep P hline).toSubmodule` is Spin-invariant. -/
theorem isInvariantForm_spinPlusSubrep_chevalleyRevForm (hline : P.line = ⊥) :
    TauCeti.Representation.IsInvariantForm (spinPlusSubrep P hline).toRepresentation
      ((P.chevalleyRevForm b).restrict (spinPlusSubrep P hline).toSubmodule) :=
  (P.isInvariantForm_spinRep_chevalleyRevForm b (Or.inl hline)).restrict _

/-- `(P.chevalleyRevForm b).restrict (spinMinusSubrep P hline).toSubmodule` is Spin-invariant. -/
theorem isInvariantForm_spinMinusSubrep_chevalleyRevForm (hline : P.line = ⊥) :
    TauCeti.Representation.IsInvariantForm (spinMinusSubrep P hline).toRepresentation
      ((P.chevalleyRevForm b).restrict (spinMinusSubrep P hline).toSubmodule) :=
  (P.isInvariantForm_spinRep_chevalleyRevForm b (Or.inl hline)).restrict _

/-- `(P.chevalleyStarForm b).restrict (spinPlusSubrep P hline).toSubmodule` is Spin-invariant. -/
theorem isInvariantForm_spinPlusSubrep_chevalleyStarForm (hline : P.line = ⊥) :
    TauCeti.Representation.IsInvariantForm (spinPlusSubrep P hline).toRepresentation
      ((P.chevalleyStarForm b).restrict (spinPlusSubrep P hline).toSubmodule) :=
  (P.isInvariantForm_spinRep_chevalleyStarForm b (Or.inl hline)).restrict _

/-- `(P.chevalleyStarForm b).restrict (spinMinusSubrep P hline).toSubmodule` is Spin-invariant. -/
theorem isInvariantForm_spinMinusSubrep_chevalleyStarForm (hline : P.line = ⊥) :
    TauCeti.Representation.IsInvariantForm (spinMinusSubrep P hline).toRepresentation
      ((P.chevalleyStarForm b).restrict (spinMinusSubrep P hline).toSubmodule) :=
  (P.isInvariantForm_spinRep_chevalleyStarForm b (Or.inl hline)).restrict _

private lemma equivDual_restrict_apply {W : Subrepresentation (spinRep Q P)}
    (hInv : TauCeti.Representation.IsInvariantForm W.toRepresentation
      ((P.chevalleyRevForm b).restrict W.toSubmodule))
    [hP : ((P.chevalleyRevForm b).restrict W.toSubmodule).IsPerfPair] (s t : W.toSubmodule) :
    PaperLib.Representation.IsInvariantForm.equivDualOfIsPerfPair hInv s t =
      P.chevalleyRevForm b s t := by
  have h := PaperLib.Representation.IsInvariantForm.equivDualOfIsPerfPair_apply hInv s t
  rwa [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at h

/-- **Even-rank positive half-spin self-duality** over any commutative ring `K`. -/
noncomputable def spinPlusSubrepEquivDualOfEven (hline : P.line = ⊥)
    (heven : Even (Fintype.card ι)) : (spinPlusSubrep P hline).toRepresentation.Equiv
      (spinPlusSubrep P hline).toRepresentation.dual := by
  let _ : ((P.chevalleyRevForm b).restrict (spinPlusSubrep P hline).toSubmodule).IsPerfPair := by
    rw [toSubmodule_spinPlusSubrep]; exact P.isPerfPair_restrict_spinPlus_chevalleyRevForm b heven
  exact PaperLib.Representation.IsInvariantForm.equivDualOfIsPerfPair
    (P.isInvariantForm_spinPlusSubrep_chevalleyRevForm b hline)

/-- Evaluation of `P.spinPlusSubrepEquivDualOfEven b hline heven` yields `P.chevalleyRevForm b`. -/
@[simp, grind =] theorem spinPlusSubrepEquivDualOfEven_apply (hline : P.line = ⊥)
    (heven : Even (Fintype.card ι)) (s t : (spinPlusSubrep P hline).toSubmodule) :
    P.spinPlusSubrepEquivDualOfEven b hline heven s t = P.chevalleyRevForm b s t := by
  let _ : ((P.chevalleyRevForm b).restrict (spinPlusSubrep P hline).toSubmodule).IsPerfPair := by
    rw [toSubmodule_spinPlusSubrep]; exact P.isPerfPair_restrict_spinPlus_chevalleyRevForm b heven
  exact equivDual_restrict_apply P b (P.isInvariantForm_spinPlusSubrep_chevalleyRevForm b hline) s t

/-- **Even-rank negative half-spin self-duality** over any commutative ring `K`. -/
noncomputable def spinMinusSubrepEquivDualOfEven (hline : P.line = ⊥)
    (heven : Even (Fintype.card ι)) : (spinMinusSubrep P hline).toRepresentation.Equiv
      (spinMinusSubrep P hline).toRepresentation.dual := by
  let _ : ((P.chevalleyRevForm b).restrict (spinMinusSubrep P hline).toSubmodule).IsPerfPair := by
    rw [toSubmodule_spinMinusSubrep]; exact P.isPerfPair_restrict_spinMinus_chevalleyRevForm b heven
  exact PaperLib.Representation.IsInvariantForm.equivDualOfIsPerfPair
    (P.isInvariantForm_spinMinusSubrep_chevalleyRevForm b hline)

/-- Evaluation of `P.spinMinusSubrepEquivDualOfEven b hline heven` yields `P.chevalleyRevForm b`. -/
@[simp, grind =] theorem spinMinusSubrepEquivDualOfEven_apply (hline : P.line = ⊥)
    (heven : Even (Fintype.card ι)) (s t : (spinMinusSubrep P hline).toSubmodule) :
    P.spinMinusSubrepEquivDualOfEven b hline heven s t = P.chevalleyRevForm b s t := by
  let _ : ((P.chevalleyRevForm b).restrict (spinMinusSubrep P hline).toSubmodule).IsPerfPair := by
    rw [toSubmodule_spinMinusSubrep]; exact P.isPerfPair_restrict_spinMinus_chevalleyRevForm b heven
  exact equivDual_restrict_apply P b (P.isInvariantForm_spinMinusSubrep_chevalleyRevForm b hline)
    s t

private lemma chiral_vanish_of_odd (hodd : Odd (Fintype.card ι))
    (B : LinearMap.BilinForm K (ExteriorAlgebra K P.W))
    (hB : ∀ S T : Finset ι, T ≠ Sᶜ → B (b.ExteriorAlgebra S) (b.ExteriorAlgebra T) = 0) :
    (∀ s ∈ spinPlus Q P, ∀ t ∈ spinPlus Q P, B s t = 0) ∧
      (∀ s ∈ spinMinus Q P, ∀ t ∈ spinMinus Q P, B s t = 0) := by
  have hz : (Fintype.card ι : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr hodd
  exact ⟨fun _ hs _ ht ↦ evenOdd_vanish_of_antidiagonal P b B hB (by rw [hz]; decide)
      ((mem_spinPlus P).mp hs) ((mem_spinPlus P).mp ht),
    fun _ hs _ ht ↦ evenOdd_vanish_of_antidiagonal P b B hB (by rw [hz]; decide)
      ((mem_spinMinus P).mp hs) ((mem_spinMinus P).mp ht)⟩

/-- When `Fintype.card ι` is odd, `P.chevalleyRevForm b` vanishes on `spinPlus × spinPlus`. -/
theorem chevalleyRevForm_eq_zero_of_odd_of_mem_spinPlus (hodd : Odd (Fintype.card ι))
    {s t : ExteriorAlgebra K P.W} (hs : s ∈ spinPlus Q P) (ht : t ∈ spinPlus Q P) :
    P.chevalleyRevForm b s t = 0 :=
  (chiral_vanish_of_odd P b hodd _
    (fun _ _ hT ↦ P.chevalleyRevForm_basis_eq_zero_of_ne_compl b hT)).1 s hs t ht

/-- When `Fintype.card ι` is odd, `P.chevalleyRevForm b` vanishes on `spinMinus × spinMinus`. -/
theorem chevalleyRevForm_eq_zero_of_odd_of_mem_spinMinus (hodd : Odd (Fintype.card ι))
    {s t : ExteriorAlgebra K P.W} (hs : s ∈ spinMinus Q P) (ht : t ∈ spinMinus Q P) :
    P.chevalleyRevForm b s t = 0 :=
  (chiral_vanish_of_odd P b hodd _
    (fun _ _ hT ↦ P.chevalleyRevForm_basis_eq_zero_of_ne_compl b hT)).2 s hs t ht

/-- When `Fintype.card ι` is odd, `P.chevalleyStarForm b` vanishes on `spinPlus × spinPlus`. -/
theorem chevalleyStarForm_eq_zero_of_odd_of_mem_spinPlus (hodd : Odd (Fintype.card ι))
    {s t : ExteriorAlgebra K P.W} (hs : s ∈ spinPlus Q P) (ht : t ∈ spinPlus Q P) :
    P.chevalleyStarForm b s t = 0 :=
  (chiral_vanish_of_odd P b hodd _
    (fun _ _ hT ↦ P.chevalleyStarForm_basis_eq_zero_of_ne_compl b hT)).1 s hs t ht

/-- When `Fintype.card ι` is odd, `P.chevalleyStarForm b` vanishes on `spinMinus × spinMinus`. -/
theorem chevalleyStarForm_eq_zero_of_odd_of_mem_spinMinus (hodd : Odd (Fintype.card ι))
    {s t : ExteriorAlgebra K P.W} (hs : s ∈ spinMinus Q P) (ht : t ∈ spinMinus Q P) :
    P.chevalleyStarForm b s t = 0 :=
  (chiral_vanish_of_odd P b hodd _
    (fun _ _ hT ↦ P.chevalleyStarForm_basis_eq_zero_of_ne_compl b hT)).2 s hs t ht

private lemma compl₁₂_subrep_apply (B : LinearMap.BilinForm K (ExteriorAlgebra K P.W))
    (U W : Subrepresentation (spinRep Q P)) (u : U.toSubmodule) (w : W.toSubmodule) :
    B.compl₁₂ U.subtype.toLinearMap W.subtype.toLinearMap u w = B u w := by
  rw [LinearMap.compl₁₂_apply, Subrepresentation.toLinearMap_subtype,
    Subrepresentation.toLinearMap_subtype, Submodule.coe_subtype, Submodule.coe_subtype]

/-- The off-diagonal `S⁺ × S⁻ → K` pairing restricting `P.chevalleyRevForm b`. -/
noncomputable def chevalleyRevPlusMinusPairing (hline : P.line = ⊥) :
    (spinPlusSubrep P hline).toSubmodule →ₗ[K] (spinMinusSubrep P hline).toSubmodule →ₗ[K] K :=
  (P.chevalleyRevForm b).compl₁₂ (spinPlusSubrep P hline).subtype.toLinearMap
    (spinMinusSubrep P hline).subtype.toLinearMap

/-- Defining equation of `TauCeti.SpinPolarizationData.chevalleyRevPlusMinusPairing`. -/
theorem chevalleyRevPlusMinusPairing_def (hline : P.line = ⊥) :
    P.chevalleyRevPlusMinusPairing b hline = (P.chevalleyRevForm b).compl₁₂
      (spinPlusSubrep P hline).subtype.toLinearMap
      (spinMinusSubrep P hline).subtype.toLinearMap := (rfl)

/-- Evaluation of `P.chevalleyRevPlusMinusPairing b hline` agrees with `P.chevalleyRevForm b`. -/
@[simp, grind =] theorem chevalleyRevPlusMinusPairing_apply (hline : P.line = ⊥)
    (s : (spinPlusSubrep P hline).toSubmodule) (t : (spinMinusSubrep P hline).toSubmodule) :
    P.chevalleyRevPlusMinusPairing b hline s t = P.chevalleyRevForm b s t :=
  compl₁₂_subrep_apply P _ _ _ s t

/-- The off-diagonal `S⁻ × S⁺ → K` pairing restricting `P.chevalleyRevForm b`. -/
noncomputable def chevalleyRevMinusPlusPairing (hline : P.line = ⊥) :
    (spinMinusSubrep P hline).toSubmodule →ₗ[K] (spinPlusSubrep P hline).toSubmodule →ₗ[K] K :=
  (P.chevalleyRevForm b).compl₁₂ (spinMinusSubrep P hline).subtype.toLinearMap
    (spinPlusSubrep P hline).subtype.toLinearMap

/-- Defining equation of `TauCeti.SpinPolarizationData.chevalleyRevMinusPlusPairing`. -/
theorem chevalleyRevMinusPlusPairing_def (hline : P.line = ⊥) :
    P.chevalleyRevMinusPlusPairing b hline = (P.chevalleyRevForm b).compl₁₂
      (spinMinusSubrep P hline).subtype.toLinearMap
      (spinPlusSubrep P hline).subtype.toLinearMap := (rfl)

/-- Evaluation of `P.chevalleyRevMinusPlusPairing b hline` agrees with `P.chevalleyRevForm b`. -/
@[simp, grind =] theorem chevalleyRevMinusPlusPairing_apply (hline : P.line = ⊥)
    (s : (spinMinusSubrep P hline).toSubmodule) (t : (spinPlusSubrep P hline).toSubmodule) :
    P.chevalleyRevMinusPlusPairing b hline s t = P.chevalleyRevForm b s t :=
  compl₁₂_subrep_apply P _ _ _ s t

/-- The off-diagonal `S⁺ × S⁻ → K` pairing restricting `P.chevalleyStarForm b`. -/
noncomputable def chevalleyStarPlusMinusPairing (hline : P.line = ⊥) :
    (spinPlusSubrep P hline).toSubmodule →ₗ[K] (spinMinusSubrep P hline).toSubmodule →ₗ[K] K :=
  (P.chevalleyStarForm b).compl₁₂ (spinPlusSubrep P hline).subtype.toLinearMap
    (spinMinusSubrep P hline).subtype.toLinearMap

/-- Defining equation of `TauCeti.SpinPolarizationData.chevalleyStarPlusMinusPairing`. -/
theorem chevalleyStarPlusMinusPairing_def (hline : P.line = ⊥) :
    P.chevalleyStarPlusMinusPairing b hline = (P.chevalleyStarForm b).compl₁₂
      (spinPlusSubrep P hline).subtype.toLinearMap
      (spinMinusSubrep P hline).subtype.toLinearMap := (rfl)

/-- Evaluation of `P.chevalleyStarPlusMinusPairing b hline` agrees with `P.chevalleyStarForm b`. -/
@[simp, grind =] theorem chevalleyStarPlusMinusPairing_apply (hline : P.line = ⊥)
    (s : (spinPlusSubrep P hline).toSubmodule) (t : (spinMinusSubrep P hline).toSubmodule) :
    P.chevalleyStarPlusMinusPairing b hline s t = P.chevalleyStarForm b s t :=
  compl₁₂_subrep_apply P _ _ _ s t

/-- The off-diagonal `S⁻ × S⁺ → K` pairing restricting `P.chevalleyStarForm b`. -/
noncomputable def chevalleyStarMinusPlusPairing (hline : P.line = ⊥) :
    (spinMinusSubrep P hline).toSubmodule →ₗ[K] (spinPlusSubrep P hline).toSubmodule →ₗ[K] K :=
  (P.chevalleyStarForm b).compl₁₂ (spinMinusSubrep P hline).subtype.toLinearMap
    (spinPlusSubrep P hline).subtype.toLinearMap

/-- Defining equation of `TauCeti.SpinPolarizationData.chevalleyStarMinusPlusPairing`. -/
theorem chevalleyStarMinusPlusPairing_def (hline : P.line = ⊥) :
    P.chevalleyStarMinusPlusPairing b hline = (P.chevalleyStarForm b).compl₁₂
      (spinMinusSubrep P hline).subtype.toLinearMap
      (spinPlusSubrep P hline).subtype.toLinearMap := (rfl)

/-- Evaluation of `P.chevalleyStarMinusPlusPairing b hline` agrees with `P.chevalleyStarForm b`. -/
@[simp, grind =] theorem chevalleyStarMinusPlusPairing_apply (hline : P.line = ⊥)
    (s : (spinMinusSubrep P hline).toSubmodule) (t : (spinPlusSubrep P hline).toSubmodule) :
    P.chevalleyStarMinusPlusPairing b hline s t = P.chevalleyStarForm b s t :=
  compl₁₂_subrep_apply P _ _ _ s t

private lemma isPerfPair_offDiag_of_antidiagonal (hline : P.line = ⊥) (hodd : Odd (Fintype.card ι))
    (B : LinearMap.BilinForm K (ExteriorAlgebra K P.W)) [B.IsPerfPair]
    (hB : ∀ S T : Finset ι, T ≠ Sᶜ → B (b.ExteriorAlgebra S) (b.ExteriorAlgebra T) = 0) :
    (B.compl₁₂ (spinPlusSubrep P hline).subtype.toLinearMap
        (spinMinusSubrep P hline).subtype.toLinearMap).IsPerfPair ∧
      (B.compl₁₂ (spinMinusSubrep P hline).subtype.toLinearMap
        (spinPlusSubrep P hline).subtype.toLinearMap).IsPerfPair := by
  obtain ⟨hpp, hmm⟩ := chiral_vanish_of_odd P b hodd B hB
  have hU : IsCompl (spinPlusSubrep P hline).toSubmodule (spinMinusSubrep P hline).toSubmodule := by
    rw [toSubmodule_spinPlusSubrep, toSubmodule_spinMinusSubrep]; exact isCompl_spinPlus_spinMinus P
  have h1 : ∀ u ∈ (spinPlusSubrep P hline).toSubmodule,
      ∀ v ∈ (spinPlusSubrep P hline).toSubmodule, B u v = 0 := fun u hu v hv ↦
    hpp u ((toSubmodule_spinPlusSubrep P hline) ▸ hu) v ((toSubmodule_spinPlusSubrep P hline) ▸ hv)
  have h2 : ∀ u ∈ (spinMinusSubrep P hline).toSubmodule,
      ∀ v ∈ (spinMinusSubrep P hline).toSubmodule, B u v = 0 := fun u hu v hv ↦
    hmm u ((toSubmodule_spinMinusSubrep P hline) ▸ hu) v
      ((toSubmodule_spinMinusSubrep P hline) ▸ hv)
  simp only [Subrepresentation.toLinearMap_subtype]
  exact ⟨isPerfPair_compl₁₂_of_isCompl B hU hU.symm h1 h2,
    isPerfPair_compl₁₂_of_isCompl B hU.symm hU h2 h1⟩

/-- `P.chevalleyRevPlusMinusPairing b hline` is perfect when `Fintype.card ι` is odd. -/
theorem isPerfPair_chevalleyRevPlusMinusPairing (hline : P.line = ⊥) (hodd : Odd (Fintype.card ι)) :
    (P.chevalleyRevPlusMinusPairing b hline).IsPerfPair :=
  (isPerfPair_offDiag_of_antidiagonal P b hline hodd _ fun _ _ ↦
    P.chevalleyRevForm_basis_eq_zero_of_ne_compl b).1

/-- `P.chevalleyRevMinusPlusPairing b hline` is perfect when `Fintype.card ι` is odd. -/
theorem isPerfPair_chevalleyRevMinusPlusPairing (hline : P.line = ⊥) (hodd : Odd (Fintype.card ι)) :
    (P.chevalleyRevMinusPlusPairing b hline).IsPerfPair :=
  (isPerfPair_offDiag_of_antidiagonal P b hline hodd _ fun _ _ ↦
    P.chevalleyRevForm_basis_eq_zero_of_ne_compl b).2

/-- `P.chevalleyStarPlusMinusPairing b hline` is perfect when `Fintype.card ι` is odd. -/
theorem isPerfPair_chevalleyStarPlusMinusPairing (hline : P.line = ⊥)
    (hodd : Odd (Fintype.card ι)) : (P.chevalleyStarPlusMinusPairing b hline).IsPerfPair :=
  (isPerfPair_offDiag_of_antidiagonal P b hline hodd _ fun _ _ ↦
    P.chevalleyStarForm_basis_eq_zero_of_ne_compl b).1

/-- `P.chevalleyStarMinusPlusPairing b hline` is perfect when `Fintype.card ι` is odd. -/
theorem isPerfPair_chevalleyStarMinusPlusPairing (hline : P.line = ⊥)
    (hodd : Odd (Fintype.card ι)) : (P.chevalleyStarMinusPlusPairing b hline).IsPerfPair :=
  (isPerfPair_offDiag_of_antidiagonal P b hline hodd _ fun _ _ ↦
    P.chevalleyStarForm_basis_eq_zero_of_ne_compl b).2

private lemma isInvariantPairing_compl₁₂ {B : LinearMap.BilinForm K (ExteriorAlgebra K P.W)}
    (hB : TauCeti.Representation.IsInvariantForm (spinRep Q P) B)
    (U W : Subrepresentation (spinRep Q P)) :
    PaperLib.Representation.IsInvariantPairing U.toRepresentation W.toRepresentation
      (B.compl₁₂ U.subtype.toLinearMap W.subtype.toLinearMap) :=
  (PaperLib.Representation.isInvariantPairing_self_iff.mpr hB).compl₁₂ U.subtype W.subtype

/-- `P.chevalleyRevMinusPlusPairing b hline` is `(spinMinusSubrep, spinPlusSubrep)`-invariant. -/
theorem isInvariantPairing_chevalleyRevMinusPlusPairing (hline : P.line = ⊥) :
    PaperLib.Representation.IsInvariantPairing (spinMinusSubrep P hline).toRepresentation
      (spinPlusSubrep P hline).toRepresentation (P.chevalleyRevMinusPlusPairing b hline) :=
  isInvariantPairing_compl₁₂ P (P.isInvariantForm_spinRep_chevalleyRevForm b (Or.inl hline)) _ _

/-- `P.chevalleyRevPlusMinusPairing b hline` is `(spinPlusSubrep, spinMinusSubrep)`-invariant. -/
theorem isInvariantPairing_chevalleyRevPlusMinusPairing (hline : P.line = ⊥) :
    PaperLib.Representation.IsInvariantPairing (spinPlusSubrep P hline).toRepresentation
      (spinMinusSubrep P hline).toRepresentation (P.chevalleyRevPlusMinusPairing b hline) :=
  isInvariantPairing_compl₁₂ P (P.isInvariantForm_spinRep_chevalleyRevForm b (Or.inl hline)) _ _

/-- `P.chevalleyStarMinusPlusPairing b hline` is `(spinMinusSubrep, spinPlusSubrep)`-invariant. -/
theorem isInvariantPairing_chevalleyStarMinusPlusPairing (hline : P.line = ⊥) :
    PaperLib.Representation.IsInvariantPairing (spinMinusSubrep P hline).toRepresentation
      (spinPlusSubrep P hline).toRepresentation (P.chevalleyStarMinusPlusPairing b hline) :=
  isInvariantPairing_compl₁₂ P (P.isInvariantForm_spinRep_chevalleyStarForm b (Or.inl hline)) _ _

/-- `P.chevalleyStarPlusMinusPairing b hline` is `(spinPlusSubrep, spinMinusSubrep)`-invariant. -/
theorem isInvariantPairing_chevalleyStarPlusMinusPairing (hline : P.line = ⊥) :
    PaperLib.Representation.IsInvariantPairing (spinPlusSubrep P hline).toRepresentation
      (spinMinusSubrep P hline).toRepresentation (P.chevalleyStarPlusMinusPairing b hline) :=
  isInvariantPairing_compl₁₂ P (P.isInvariantForm_spinRep_chevalleyStarForm b (Or.inl hline)) _ _

/-- **Odd-rank half-spin contragredient cross-duality (`S⁻ ≃ (S⁺)∨`)** over any `CommRing K`. -/
noncomputable def spinMinusSubrepEquivDualOfOdd (hline : P.line = ⊥) (hodd : Odd (Fintype.card ι)) :
    (spinMinusSubrep P hline).toRepresentation.Equiv
      (spinPlusSubrep P hline).toRepresentation.dual := by
  let _ := P.isPerfPair_chevalleyRevMinusPlusPairing b hline hodd
  exact (P.isInvariantPairing_chevalleyRevMinusPlusPairing b hline).equivDual

/-- Evaluation of `P.spinMinusSubrepEquivDualOfOdd b hline hodd` recovers `P.chevalleyRevForm b`. -/
@[simp, grind =] theorem spinMinusSubrepEquivDualOfOdd_apply (hline : P.line = ⊥)
    (hodd : Odd (Fintype.card ι)) (s : (spinMinusSubrep P hline).toSubmodule)
    (t : (spinPlusSubrep P hline).toSubmodule) :
    P.spinMinusSubrepEquivDualOfOdd b hline hodd s t = P.chevalleyRevForm b s t := by
  let _ := P.isPerfPair_chevalleyRevMinusPlusPairing b hline hodd
  exact (PaperLib.Representation.IsInvariantPairing.equivDual_apply
    (P.isInvariantPairing_chevalleyRevMinusPlusPairing b hline) s t).trans
    (P.chevalleyRevMinusPlusPairing_apply b hline s t)

/-- **Odd-rank half-spin contragredient cross-duality (`S⁺ ≃ (S⁻)∨`)** over any `CommRing K`. -/
noncomputable def spinPlusSubrepEquivDualOfOdd (hline : P.line = ⊥) (hodd : Odd (Fintype.card ι)) :
    (spinPlusSubrep P hline).toRepresentation.Equiv
      (spinMinusSubrep P hline).toRepresentation.dual := by
  let _ := P.isPerfPair_chevalleyRevPlusMinusPairing b hline hodd
  exact (P.isInvariantPairing_chevalleyRevPlusMinusPairing b hline).equivDual

/-- Evaluation of `P.spinPlusSubrepEquivDualOfOdd b hline hodd` recovers `P.chevalleyRevForm b`. -/
@[simp, grind =] theorem spinPlusSubrepEquivDualOfOdd_apply (hline : P.line = ⊥)
    (hodd : Odd (Fintype.card ι)) (s : (spinPlusSubrep P hline).toSubmodule)
    (t : (spinMinusSubrep P hline).toSubmodule) :
    P.spinPlusSubrepEquivDualOfOdd b hline hodd s t = P.chevalleyRevForm b s t := by
  let _ := P.isPerfPair_chevalleyRevPlusMinusPairing b hline hodd
  exact (PaperLib.Representation.IsInvariantPairing.equivDual_apply
    (P.isInvariantPairing_chevalleyRevPlusMinusPairing b hline) s t).trans
    (P.chevalleyRevPlusMinusPairing_apply b hline s t)
end ChiralDuality

section OddNonSelfDuality
private lemma isEmpty_equiv_chiral_of_basis {K V ι : Type*} [Field K] [IsSepClosed K]
    [NeZero (2 : K)] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (P : SpinPolarizationData Q) [Finite ι] (b : Module.Basis ι K P.W) (hline : P.line = ⊥) :
    IsEmpty ((spinPlusSubrep P hline).toRepresentation.Equiv
      (spinMinusSubrep P hline).toRepresentation) := by
  have := Module.Finite.of_basis b; have : Module.Finite K P.W' := .equiv P.pairingEquiv.symm
  have : Module.Finite K P.line := .of_injective P.lineCoordinate P.lineCoordinate_injective
  have := Module.Finite.equiv P.decompositionEquiv
  have := invertibleOfNonzero (NeZero.ne (2 : K))
  exact isEmpty_equiv_spinPlusSubrep_spinMinusSubrep P hline
variable {K V ι : Type*} [Field K] [IsSepClosed K] [NeZero (2 : K)]
  [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
  (P : SpinPolarizationData Q) [Fintype ι] [LinearOrder ι] (b : Module.Basis ι K P.W)
include b in
/-- **Odd-rank positive half-spin non-self-duality** over separably closed fields (`2 ≠ 0`). -/
theorem isEmpty_spinPlusSubrep_equiv_dual_of_odd (hline : P.line = ⊥)
    (hodd : Odd (Fintype.card ι)) : IsEmpty ((spinPlusSubrep P hline).toRepresentation.Equiv
      (spinPlusSubrep P hline).toRepresentation.dual) :=
  ⟨fun ePlus ↦ (isEmpty_equiv_chiral_of_basis P b hline).false
    (ePlus.trans (P.spinMinusSubrepEquivDualOfOdd b hline hodd).symm)⟩

include b in
/-- **Odd-rank negative half-spin non-self-duality** over separably closed fields (`2 ≠ 0`). -/
theorem isEmpty_spinMinusSubrep_equiv_dual_of_odd (hline : P.line = ⊥)
    (hodd : Odd (Fintype.card ι)) : IsEmpty ((spinMinusSubrep P hline).toRepresentation.Equiv
      (spinMinusSubrep P hline).toRepresentation.dual) :=
  ⟨fun eMinus ↦ (isEmpty_equiv_chiral_of_basis P b hline).false
    ((P.spinPlusSubrepEquivDualOfOdd b hline hodd).trans eMinus.symm)⟩
end OddNonSelfDuality

section Witnesses
/-- Concrete even-rank (`r = 2`, `Spin₄`) witness on `splitEvenPolarization ℚ 2`. -/
theorem chevalleyForms_splitEvenPolarization_two_witness :
    let P := splitEvenPolarization ℚ 2; let b := splitEvenBasis ℚ 2
    let hL := splitEvenPolarization_line ℚ 2
    P.chevalleyRevForm b 1 (b.ExteriorAlgebra Finset.univ) = 1 ∧
      (P.chevalleyRevForm b).IsAlt ∧ (P.chevalleyStarForm b).IsAlt ∧
      ¬ (P.chevalleyRevForm b).IsSymm ∧
      TauCeti.Representation.IsInvariantForm (spinRep (splitEvenForm ℚ 2) P)
        (P.chevalleyRevForm b) ∧ Nonempty ((spinPlusSubrep P hL).toRepresentation.Equiv
        (spinPlusSubrep P hL).toRepresentation.dual) ∧
      Nonempty ((spinMinusSubrep P hL).toRepresentation.Equiv
        (spinMinusSubrep P hL).toRepresentation.dual) := by
  let P := splitEvenPolarization ℚ 2; let b := splitEvenBasis ℚ 2
  have heven : Even (Fintype.card (Fin 2)) := by decide
  have hoddRev : Odd ((Fintype.card (Fin 2)).choose 2) := by decide
  have hval : P.chevalleyRevForm b 1 (b.ExteriorAlgebra Finset.univ) = 1 := by
    rw [chevalleyRevForm_apply, reverse.map_one, one_mul, b.topIntegral_basis_univ]
  refine ⟨hval, P.isAlt_chevalleyRevForm_of_odd_choose_two b hoddRev,
    P.isAlt_chevalleyStarForm_of_odd_choose_two b (by decide), fun hsymm ↦ ?_,
    P.isInvariantForm_spinRep_chevalleyRevForm b (Or.inr heven),
    ⟨P.spinPlusSubrepEquivDualOfEven b _ heven⟩, ⟨P.spinMinusSubrepEquivDualOfEven b _ heven⟩⟩
  have hzero := TauCeti.BilinForm.eq_zero_of_isSymm_of_isAlt (IsRegular.of_ne_zero two_ne_zero).left
    hsymm (P.isAlt_chevalleyRevForm_of_odd_choose_two b hoddRev)
  exact one_ne_zero (hval.symm.trans (DFunLike.congr_fun (DFunLike.congr_fun hzero 1) _))

/-- Concrete odd-rank (`r = 3`, `Spin₆`) witness on `splitEvenPolarization ℚ 3`. -/
theorem chevalleyForms_splitEvenPolarization_three_witness :
    let P := splitEvenPolarization ℚ 3; let b := splitEvenBasis ℚ 3
    let hL := splitEvenPolarization_line ℚ 3
    P.chevalleyStarForm b 1 (b.ExteriorAlgebra Finset.univ) = 1 ∧
      (P.chevalleyRevForm b).IsAlt ∧ (P.chevalleyStarForm b).IsSymm ∧
      TauCeti.Representation.IsInvariantForm (pinRep (splitEvenForm ℚ 3) P)
        (P.chevalleyStarForm b) ∧
      (∀ s ∈ spinPlus (splitEvenForm ℚ 3) P, ∀ t ∈ spinPlus (splitEvenForm ℚ 3) P,
        P.chevalleyRevForm b s t = 0) ∧ Nonempty ((spinMinusSubrep P hL).toRepresentation.Equiv
        (spinPlusSubrep P hL).toRepresentation.dual) ∧
      Nonempty ((spinPlusSubrep P hL).toRepresentation.Equiv
        (spinMinusSubrep P hL).toRepresentation.dual) := by
  let P := splitEvenPolarization ℚ 3; let b := splitEvenBasis ℚ 3
  have hodd : Odd (Fintype.card (Fin 3)) := by decide
  exact ⟨by rw [chevalleyStarForm_apply, star_one, one_mul, b.topIntegral_basis_univ],
    P.isAlt_chevalleyRevForm_of_odd_choose_two b (by decide),
    P.isSymm_chevalleyStarForm_of_even_choose_two b (by decide),
    P.isInvariantForm_pinRep_chevalleyStarForm b (Or.inr hodd),
    fun _ hs _ ht ↦ P.chevalleyRevForm_eq_zero_of_odd_of_mem_spinPlus b hodd hs ht,
    ⟨P.spinMinusSubrepEquivDualOfOdd b _ hodd⟩, ⟨P.spinPlusSubrepEquivDualOfOdd b _ hodd⟩⟩

/-- Concrete odd-ambient-dimension (`dim V = 5`, `r = 2`, `Spin₅`) witness over `ℚ`. -/
theorem chevalleyForms_splitOddPolarization_two_witness :
    let P := splitOddPolarization ℚ 2; let b := splitOddBasis ℚ 2
    P.line ≠ ⊥ ∧ TauCeti.Representation.IsInvariantForm (spinRep (splitOddForm ℚ 2) P)
        (P.chevalleyRevForm b) ∧
      Nonempty ((spinRep (splitOddForm ℚ 2) P).Equiv (spinRep (splitOddForm ℚ 2) P).dual) ∧
      ∃ z : P.line, P.chevalleyStarForm b (P.lineOperator z 1) (b.ExteriorAlgebra Finset.univ) =
          P.chevalleyStarForm b 1 (P.lineOperator z (b.ExteriorAlgebra Finset.univ)) ∧
        P.chevalleyStarForm b (P.lineOperator z 1) (b.ExteriorAlgebra Finset.univ) ≠
          -P.chevalleyStarForm b 1 (P.lineOperator z (b.ExteriorAlgebra Finset.univ)) := by
  let P := splitOddPolarization ℚ 2; let b := splitOddBasis ℚ 2
  let topVec : ExteriorAlgebra ℚ P.W := b.ExteriorAlgebra Finset.univ
  have heven : Even (Fintype.card (Fin 2)) := by decide
  have hline_ne : P.line ≠ ⊥ := fun hbot ↦ one_ne_zero (by
    have h := congrArg P.lineCoordinate (line_zero_of_bot P hbot (splitOddRemainderOne ℚ 2))
    rwa [splitOddPolarization_lineCoordinate_remainderOne, map_zero] at h)
  have hlhs : P.chevalleyStarForm b (P.lineOperator (splitOddRemainderOne ℚ 2) 1) topVec = 1 := by
    rw [SpinPolarizationData.lineOperator_apply, splitOddPolarization_lineCoordinate_remainderOne,
      one_smul, map_one (involute (Q := (0 : QuadraticForm ℚ P.W))), chevalleyStarForm_apply,
      star_one, one_mul, b.topIntegral_basis_univ]
  have hswap : P.chevalleyStarForm b (P.lineOperator (splitOddRemainderOne ℚ 2) 1) topVec =
      P.chevalleyStarForm b 1 (P.lineOperator (splitOddRemainderOne ℚ 2) topVec) := by
    rw [P.chevalleyStarForm_lineOperator_left b, heven.neg_one_pow, one_mul]
  exact ⟨hline_ne, P.isInvariantForm_spinRep_chevalleyRevForm b (Or.inr heven),
    P.nonempty_spinRep_equiv_dual b, splitOddRemainderOne ℚ 2, hswap,
    by rw [← hswap, hlhs]; norm_num⟩
end Witnesses
end TauCeti.SpinPolarizationData
