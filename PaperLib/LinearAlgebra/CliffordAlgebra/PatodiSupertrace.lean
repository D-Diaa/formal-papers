module

public import PaperLib.LinearAlgebra.CliffordAlgebra.BerezinIntegral
public import TauCeti.RepresentationTheory.Spin.HalfSpin.Basic

import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.Monomials
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension

/-!
# Exterior Operator Supertrace and Patodi's Chirality Supertrace Theorem

Over an arbitrary commutative ring `K`, this module defines the exterior operator supertrace
`ExteriorAlgebra.operatorSupertrace` on the polarized Fock spinor module `ExteriorAlgebra K P.W`,
proves finite freeness of the half-spin summands `TauCeti.spinPlus` and `TauCeti.spinMinus`,
establishes the half-spin trace difference formula on even elements and odd supertrace vanishing,
constructs the interleaved symplectic basis `TauCeti.SpinPolarizationData.interleavedBasis`, and
proves Patodi's chirality supertrace theorem identifying the operator supertrace of the Fock action
with `(-1) ^ l` times the Berezin–Clifford integral:

1. **Exterior operator supertrace and half-spin trace decomposition**:
   - `ExteriorAlgebra.operatorSupertrace`, `TauCeti.instFreeSpinPlus`,
     `TauCeti.instFiniteSpinPlus`, `TauCeti.instFreeSpinMinus`, `TauCeti.instFiniteSpinMinus`,
     `TauCeti.operatorSupertrace_spinAction_even`, and
     `TauCeti.operatorSupertrace_spinAction_eq_zero_of_mem_odd`.
2. **Interleaved symplectic bases for even polarizations**:
   - `TauCeti.SpinPolarizationData.interleaveFinEquiv`,
     `TauCeti.SpinPolarizationData.evenPolarizationEquiv`, and
     `TauCeti.SpinPolarizationData.interleavedBasis`.
3. **Patodi's chirality supertrace theorem**:
   - `TauCeti.operatorSupertrace_spinAction_eq_berezinIntegral`,
     `TauCeti.operatorSupertrace_spinAction_eq_zero_of_mem_filtration`, and
     `TauCeti.operatorSupertrace_spinAction_prod_basis_mul_dualBasis`.

## Main declarations

- `ExteriorAlgebra.operatorSupertrace`, `ExteriorAlgebra.operatorSupertrace_apply`
- `TauCeti.instFreeSpinPlus`, `TauCeti.instFiniteSpinPlus`,
  `TauCeti.instFreeSpinMinus`, `TauCeti.instFiniteSpinMinus`
- `TauCeti.operatorSupertrace_spinAction_even`,
  `TauCeti.operatorSupertrace_spinAction_eq_zero_of_mem_odd`
- `TauCeti.SpinPolarizationData.interleaveFinEquiv`,
  `TauCeti.SpinPolarizationData.evenPolarizationEquiv`,
  `TauCeti.SpinPolarizationData.interleavedBasis`
- `TauCeti.operatorSupertrace_spinAction_eq_berezinIntegral`,
  `TauCeti.operatorSupertrace_spinAction_eq_zero_of_mem_filtration`,
  `TauCeti.operatorSupertrace_spinAction_prod_basis_mul_dualBasis`
-/

public section

namespace ExteriorAlgebra

/-- The **exterior operator supertrace** `Str_S : Module.End K (ExteriorAlgebra K W) →ₗ[K] K`
on the exterior algebra of a `K`-module `W`, defined by `T ↦ Tr(involute ∘ₗ T)`. -/
noncomputable def operatorSupertrace {K W : Type*} [CommRing K] [AddCommGroup W] [Module K W] :
    Module.End K (ExteriorAlgebra K W) →ₗ[K] K :=
  LinearMap.trace K (ExteriorAlgebra K W) ∘ₗ
    LinearMap.llcomp K (ExteriorAlgebra K W) (ExteriorAlgebra K W) (ExteriorAlgebra K W)
      (CliffordAlgebra.involute (Q := (0 : QuadraticForm K W))).toLinearMap

/-- Defining formula for `ExteriorAlgebra.operatorSupertrace`. -/
theorem operatorSupertrace_def {K W : Type*} [CommRing K] [AddCommGroup W] [Module K W] :
    operatorSupertrace (K := K) (W := W) =
      LinearMap.trace K (ExteriorAlgebra K W) ∘ₗ
        LinearMap.llcomp K (ExteriorAlgebra K W) (ExteriorAlgebra K W) (ExteriorAlgebra K W)
          (CliffordAlgebra.involute (Q := (0 : QuadraticForm K W))).toLinearMap :=
  (rfl)

/-- Pointwise evaluation `operatorSupertrace T = Tr(involute ∘ₗ T)`. -/
@[simp, grind =]
theorem operatorSupertrace_apply {K W : Type*} [CommRing K] [AddCommGroup W] [Module K W]
    (T : Module.End K (ExteriorAlgebra K W)) :
    operatorSupertrace T =
      LinearMap.trace K (ExteriorAlgebra K W)
        ((CliffordAlgebra.involute (Q := (0 : QuadraticForm K W))).toLinearMap ∘ₗ T) :=
  (rfl)

end ExteriorAlgebra

namespace TauCeti

section HalfSpinSupertrace

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

private theorem exteriorEvenOddVec_mem {W : Type*} [AddCommGroup W] [Module K W]
    {I : Type*} [LinearOrder I] (b : Module.Basis I K W)
    (p : ZMod 2) (s : {s : Finset I // (s.card : ZMod 2) = p}) :
    b.ExteriorAlgebra s.1 ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm K W) p := by
  have h := b.exteriorAlgebra_mem_evenOdd_card s.1
  rwa [s.2] at h

private noncomputable def exteriorEvenOddVec {W : Type*} [AddCommGroup W] [Module K W]
    {I : Type*} [LinearOrder I] (b : Module.Basis I K W)
    (p : ZMod 2) (s : {s : Finset I // (s.card : ZMod 2) = p}) :
    CliffordAlgebra.evenOdd (0 : QuadraticForm K W) p :=
  ⟨b.ExteriorAlgebra s.1, exteriorEvenOddVec_mem b p s⟩

private theorem exteriorEvenOddVec_linearIndependent {W : Type*} [AddCommGroup W] [Module K W]
    {I : Type*} [LinearOrder I] (b : Module.Basis I K W) (p : ZMod 2) :
    LinearIndependent K (exteriorEvenOddVec b p) := by
  apply LinearIndependent.of_comp (CliffordAlgebra.evenOdd (0 : QuadraticForm K W) p).subtype
  change LinearIndependent K (fun s : {s : Finset I // (s.card : ZMod 2) = p} ↦
    b.ExteriorAlgebra s.1)
  exact b.ExteriorAlgebra.linearIndependent.comp Subtype.val Subtype.val_injective

private theorem exteriorEvenOddVec_span {W : Type*} [AddCommGroup W] [Module K W]
    {I : Type*} [Finite I] [LinearOrder I] (b : Module.Basis I K W) (p : ZMod 2) :
    ⊤ ≤ Submodule.span K (Set.range (exteriorEvenOddVec b p)) := by
  cases nonempty_fintype I
  intro x _
  have hx := b.mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero.mp x.2
  have hsum : x = ∑ s : {s : Finset I // (s.card : ZMod 2) = p},
      b.ExteriorAlgebra.repr (x : ExteriorAlgebra K W) s.1 • exteriorEvenOddVec b p s := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    conv_lhs => rw [← b.ExteriorAlgebra.sum_repr (x : ExteriorAlgebra K W)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Finset I ↦
      (t.card : ZMod 2) = p)]
    have hzero : ∑ t ∈ Finset.univ.filter (fun t : Finset I ↦ ¬(t.card : ZMod 2) = p),
        b.ExteriorAlgebra.repr (x : ExteriorAlgebra K W) t • b.ExteriorAlgebra t = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        rw [hx t (Finset.mem_filter.mp ht).2, zero_smul]
    rw [hzero, add_zero]
    exact (Finset.sum_subtype (Finset.univ.filter (fun t : Finset I ↦ (t.card : ZMod 2) = p))
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun t ↦ b.ExteriorAlgebra.repr (x : ExteriorAlgebra K W) t • b.ExteriorAlgebra t)).trans
        (Finset.sum_congr rfl fun s _ ↦ (SetLike.val_smul _ _ (exteriorEvenOddVec b p s)).symm)
  rw [hsum]
  exact Submodule.sum_mem _ fun s _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self s))

private noncomputable def exteriorEvenOddBasis {W : Type*} [AddCommGroup W] [Module K W]
    {I : Type*} [Finite I] [LinearOrder I] (b : Module.Basis I K W) (p : ZMod 2) :
    Module.Basis {s : Finset I // (s.card : ZMod 2) = p} K
      (CliffordAlgebra.evenOdd (0 : QuadraticForm K W) p) :=
  Module.Basis.mk (exteriorEvenOddVec_linearIndependent b p) (exteriorEvenOddVec_span b p)

private lemma free_and_finite_evenOdd_zero_form {W : Type*} [AddCommGroup W] [Module K W]
    [Module.Free K W] [Module.Finite K W] (p : ZMod 2) :
    Module.Free K (CliffordAlgebra.evenOdd (0 : QuadraticForm K W) p) ∧
      Module.Finite K (CliffordAlgebra.evenOdd (0 : QuadraticForm K W) p) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · have : Subsingleton (CliffordAlgebra.evenOdd (0 : QuadraticForm K W) p) :=
      Module.subsingleton K _
    let b0 : Module.Basis Empty K (CliffordAlgebra.evenOdd (0 : QuadraticForm K W) p) :=
      Module.Basis.empty _
    exact ⟨Module.Free.of_basis b0, Module.Finite.of_basis b0⟩
  · classical
    let b := Module.Free.chooseBasis K W
    have : Finite (Module.Free.ChooseBasisIndex K W) := Module.Finite.finite_basis b
    let : LinearOrder (Module.Free.ChooseBasisIndex K W) := linearOrderOfSTO WellOrderingRel
    exact ⟨Module.Free.of_basis (exteriorEvenOddBasis b p),
      Module.Finite.of_basis (exteriorEvenOddBasis b p)⟩

/-- Over any commutative ring `K`, when `P.W` is finite free, the even half-spin module
`spinPlus Q P` is free over `K`. -/
instance instFreeSpinPlus [Module.Free K P.W] [Module.Finite K P.W] :
    Module.Free K (spinPlus Q P) := by
  rw [spinPlus_def]
  exact (free_and_finite_evenOdd_zero_form 0).1

/-- Over any commutative ring `K`, when `P.W` is finite free, the even half-spin module
`spinPlus Q P` is finitely generated over `K`. -/
instance instFiniteSpinPlus [Module.Free K P.W] [Module.Finite K P.W] :
    Module.Finite K (spinPlus Q P) := by
  rw [spinPlus_def]
  exact (free_and_finite_evenOdd_zero_form 0).2

/-- Over any commutative ring `K`, when `P.W` is finite free, the odd half-spin module
`spinMinus Q P` is free over `K`. -/
instance instFreeSpinMinus [Module.Free K P.W] [Module.Finite K P.W] :
    Module.Free K (spinMinus Q P) := by
  rw [spinMinus_def]
  exact (free_and_finite_evenOdd_zero_form 1).1

/-- Over any commutative ring `K`, when `P.W` is finite free, the odd half-spin module
`spinMinus Q P` is finitely generated over `K`. -/
instance instFiniteSpinMinus [Module.Free K P.W] [Module.Finite K P.W] :
    Module.Finite K (spinMinus Q P) := by
  rw [spinMinus_def]
  exact (free_and_finite_evenOdd_zero_form 1).2

/-- **Half-spin trace difference formula**: for an even polarization (`P.line = ⊥`) with `P.W`
finite free over `K` and any `x : CliffordAlgebra.even Q`, the exterior operator supertrace of
`spinAction Q P x` equals `Tr_{S^+}(spinPlusAction x) - Tr_{S^-}(spinMinusAction x)`. -/
theorem operatorSupertrace_spinAction_even [Module.Free K P.W] [Module.Finite K P.W]
    (hline : P.line = ⊥) (x : CliffordAlgebra.even Q) :
    ExteriorAlgebra.operatorSupertrace (spinAction Q P x) =
      LinearMap.trace K (spinPlus Q P) (spinPlusAction Q P hline x) -
        LinearMap.trace K (spinMinus Q P) (spinMinusAction Q P hline x) := by
  let E := Submodule.prodEquivOfIsCompl (spinPlus Q P) (spinMinus Q P)
    (isCompl_spinPlus_spinMinus P)
  let G := LinearMap.prodMap (spinPlusAction Q P hline x) (-spinMinusAction Q P hline x)
  have hconj : E.conj G =
      (CliffordAlgebra.involute (Q := (0 : QuadraticForm K P.W))).toLinearMap ∘ₗ
        spinAction Q P x := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := E.surjective y
    have ha : (spinPlusAction Q P hline x a : ExteriorAlgebra K P.W) ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm K P.W) 0 :=
      (mem_spinPlus P).mp (spinPlusAction Q P hline x a).2
    have hb : (spinMinusAction Q P hline x b : ExteriorAlgebra K P.W) ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm K P.W) 1 :=
      (mem_spinMinus P).mp (spinMinusAction Q P hline x b).2
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, E.symm_apply_apply]
    dsimp only [G, E]
    rw [LinearMap.prodMap_apply, LinearMap.neg_apply, Submodule.coe_prodEquivOfIsCompl',
      Submodule.coe_prodEquivOfIsCompl', AlgHom.toLinearMap_apply, map_add,
      map_add, ← coe_spinPlusAction_apply P hline x a, ← coe_spinMinusAction_apply P hline x b,
      CliffordAlgebra.involute_eq_of_mem_even ha, CliffordAlgebra.involute_eq_of_mem_odd hb,
      Submodule.coe_neg]
  rw [ExteriorAlgebra.operatorSupertrace_apply, ← hconj, LinearMap.trace_conj' G E,
    LinearMap.trace_prodMap', map_neg (LinearMap.trace K (spinMinus Q P)), sub_eq_add_neg]

/-- **Odd vanishing of the spinor operator supertrace**: for an even polarization (`P.line = ⊥`)
with `P.W` finite free over `K` and any `x ∈ CliffordAlgebra.evenOdd Q 1`,
`ExteriorAlgebra.operatorSupertrace (spinAction Q P x) = 0`. -/
theorem operatorSupertrace_spinAction_eq_zero_of_mem_odd [Module.Free K P.W] [Module.Finite K P.W]
    (hline : P.line = ⊥) {x : CliffordAlgebra Q} (hx : x ∈ CliffordAlgebra.evenOdd Q 1) :
    ExteriorAlgebra.operatorSupertrace (spinAction Q P x) = 0 := by
  let E := Submodule.prodEquivOfIsCompl (spinPlus Q P) (spinMinus Q P)
    (isCompl_spinPlus_spinMinus P)
  let T : Module.End K (ExteriorAlgebra K P.W) :=
    (CliffordAlgebra.involute (Q := (0 : QuadraticForm K P.W))).toLinearMap ∘ₗ
      spinAction Q P x
  let F := E.symm.toLinearMap ∘ₗ T ∘ₗ E.toLinearMap
  have hconj : E.conj F = T := LinearMap.ext fun y ↦ by simp [F, LinearEquiv.conj_apply]
  have hF0 (a : spinPlus Q P) : (F (a, 0)).1 = 0 := by
    have hmem : spinAction Q P x a ∈ spinMinus Q P :=
      map_spinAction_spinPlus_le_spinMinus P hline hx ⟨a, a.2, rfl⟩
    have hT : T a ∈ spinMinus Q P := by
      simpa only [T, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        CliffordAlgebra.involute_eq_of_mem_odd ((mem_spinMinus P).mp hmem)] using neg_mem hmem
    have heq : E (F (a, 0)) = E (0, ⟨T a, hT⟩) := by
      simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, E.apply_symm_apply]
      dsimp only [E]
      rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl']
      simp
    exact congrArg Prod.fst (E.injective heq)
  have hF1 (b : spinMinus Q P) : (F (0, b)).2 = 0 := by
    have hmem : spinAction Q P x b ∈ spinPlus Q P :=
      map_spinAction_spinMinus_le_spinPlus P hline hx ⟨b, b.2, rfl⟩
    have hT : T b ∈ spinPlus Q P := by
      simpa only [T, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        CliffordAlgebra.involute_eq_of_mem_even ((mem_spinPlus P).mp hmem)] using hmem
    have heq : E (F (0, b)) = E (⟨T b, hT⟩, 0) := by
      simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, E.apply_symm_apply]
      dsimp only [E]
      rw [Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl']
      simp
    exact congrArg Prod.snd (E.injective heq)
  let u := LinearMap.fst K (spinPlus Q P) (spinMinus Q P) ∘ₗ F ∘ₗ
    LinearMap.inr K (spinPlus Q P) (spinMinus Q P)
  let v := LinearMap.snd K (spinPlus Q P) (spinMinus Q P) ∘ₗ F ∘ₗ
    LinearMap.inl K (spinPlus Q P) (spinMinus Q P)
  have hsplit : F =
      LinearMap.inl K (spinPlus Q P) (spinMinus Q P) ∘ₗ (u ∘ₗ LinearMap.snd K _ _) +
        LinearMap.inr K (spinPlus Q P) (spinMinus Q P) ∘ₗ (v ∘ₗ LinearMap.fst K _ _) := by
    refine LinearMap.ext fun p ↦ ?_
    rcases p with ⟨a, b⟩
    have hp : ((a, b) : spinPlus Q P × spinMinus Q P) = (a, 0) + (0, b) := by ext <;> simp
    rw [hp, map_add, map_add]
    refine Prod.ext ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply, Prod.fst_add, u, hF0 a,
        hF0 0, zero_add, add_zero]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply, Prod.snd_add, v, hF1 b,
        hF1 0, zero_add, add_zero]
  have heqT : (CliffordAlgebra.involute (Q := (0 : QuadraticForm K P.W))).toLinearMap ∘ₗ
      spinAction Q P x = T := rfl
  have ht1 : LinearMap.trace K (spinPlus Q P × spinMinus Q P)
      (LinearMap.inl K (spinPlus Q P) (spinMinus Q P) ∘ₗ (u ∘ₗ LinearMap.snd K _ _)) = 0 := by
    rw [← LinearMap.trace_comp_comm'
      (LinearMap.inl K (spinPlus Q P) (spinMinus Q P))
      (u ∘ₗ LinearMap.snd K (spinPlus Q P) (spinMinus Q P))]
    have h0 : (u ∘ₗ LinearMap.snd K (spinPlus Q P) (spinMinus Q P)) ∘ₗ
        LinearMap.inl K (spinPlus Q P) (spinMinus Q P) = 0 := by ext; simp
    rw [h0, map_zero]
  have ht2 : LinearMap.trace K (spinPlus Q P × spinMinus Q P)
      (LinearMap.inr K (spinPlus Q P) (spinMinus Q P) ∘ₗ (v ∘ₗ LinearMap.fst K _ _)) = 0 := by
    rw [← LinearMap.trace_comp_comm'
      (LinearMap.inr K (spinPlus Q P) (spinMinus Q P))
      (v ∘ₗ LinearMap.fst K (spinPlus Q P) (spinMinus Q P))]
    have h0 : (v ∘ₗ LinearMap.fst K (spinPlus Q P) (spinMinus Q P)) ∘ₗ
        LinearMap.inr K (spinPlus Q P) (spinMinus Q P) = 0 := by ext; simp
    rw [h0, map_zero]
  rw [ExteriorAlgebra.operatorSupertrace_apply, heqT, ← hconj,
    LinearMap.trace_conj' F E, hsplit, map_add, ht1, ht2, add_zero]

end HalfSpinSupertrace

namespace SpinPolarizationData

section InterleavedBasis

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V}

/-- Interleaving bijection `Fin l ⊕ Fin l ≃ Fin (2 * l)` sending `inl i ↦ 2 * i` and
`inr i ↦ 2 * i + 1`. -/
def interleaveFinEquiv (l : ℕ) : Fin l ⊕ Fin l ≃ Fin (2 * l) where
  toFun
    | .inl i => ⟨2 * i.1, by omega⟩
    | .inr i => ⟨2 * i.1 + 1, by omega⟩
  invFun k :=
    if k.1 % 2 = 0 then .inl ⟨k.1 / 2, by omega⟩ else .inr ⟨k.1 / 2, by omega⟩
  left_inv
    | .inl i => by
      have hm : (2 * i.1) % 2 = 0 := by omega
      have hd : (2 * i.1) / 2 = i.1 := by omega
      dsimp only
      rw [ite_eq_left hm]
      exact congrArg Sum.inl (Fin.ext hd)
    | .inr i => by
      have hm : (2 * i.1 + 1) % 2 ≠ 0 := by omega
      have hd : (2 * i.1 + 1) / 2 = i.1 := by omega
      dsimp only
      rw [ite_eq_right hm]
      exact congrArg Sum.inr (Fin.ext hd)
  right_inv k := by
    by_cases h : k.1 % 2 = 0
    · dsimp only
      rw [ite_eq_left h]
      exact Fin.ext (by dsimp only; omega)
    · dsimp only
      rw [ite_eq_right h]
      exact Fin.ext (by dsimp only; omega)

/-- `interleaveFinEquiv l` sends `.inl i` to the even index `2 * i`. -/
@[simp, grind =]
theorem interleaveFinEquiv_inl {l : ℕ} (i : Fin l) :
    interleaveFinEquiv l (.inl i) = ⟨2 * i.1, by omega⟩ :=
  (rfl)

/-- `interleaveFinEquiv l` sends `.inr i` to the odd index `2 * i + 1`. -/
@[simp, grind =]
theorem interleaveFinEquiv_inr {l : ℕ} (i : Fin l) :
    interleaveFinEquiv l (.inr i) = ⟨2 * i.1 + 1, by omega⟩ :=
  (rfl)

/-- Explicit inverse formula for `interleaveFinEquiv l`. -/
theorem interleaveFinEquiv_symm_apply {l : ℕ} (k : Fin (2 * l)) :
    (interleaveFinEquiv l).symm k =
      if k.1 % 2 = 0 then .inl ⟨k.1 / 2, by omega⟩ else .inr ⟨k.1 / 2, by omega⟩ :=
  (rfl)

/-- `(interleaveFinEquiv l).symm` sends an even index `2 * i` to `.inl i`. -/
@[simp, grind =]
theorem interleaveFinEquiv_symm_two_mul {l : ℕ} (i : Fin l) :
    (interleaveFinEquiv l).symm ⟨2 * i.1, by omega⟩ = .inl i :=
  (interleaveFinEquiv l).symm_apply_apply (.inl i)

/-- `(interleaveFinEquiv l).symm` sends an odd index `2 * i + 1` to `.inr i`. -/
@[simp, grind =]
theorem interleaveFinEquiv_symm_two_mul_add_one {l : ℕ} (i : Fin l) :
    (interleaveFinEquiv l).symm ⟨2 * i.1 + 1, by omega⟩ = .inr i :=
  (interleaveFinEquiv l).symm_apply_apply (.inr i)

/-- Direct-sum `K`-linear equivalence `(P.W × P.W') ≃ₗ[K] V` for an even polarization
(`P.line = ⊥`), sending `(w, y) ↦ w + y`. -/
noncomputable def evenPolarizationEquiv (P : SpinPolarizationData Q)
    (hline : P.line = ⊥) : (P.W × P.W') ≃ₗ[K] V where
  toFun xy := (xy.1 : V) + (xy.2 : V)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
  map_smul' r x := by
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add]
  invFun v := (P.decompositionEquiv.symm v).1
  left_inv xy := by
    have h := P.decompositionEquiv_symm_apply xy.1 xy.2 0
    simpa only [Submodule.coe_zero, add_zero] using congrArg Prod.fst h
  right_inv v := by
    obtain ⟨⟨⟨w, y⟩, z⟩, rfl⟩ := P.decompositionEquiv.surjective v
    have hz : (z : V) = 0 := (Submodule.mem_bot K).mp (hline ▸ z.2)
    simp [hz]

/-- Forward evaluation `evenPolarizationEquiv hline (w, y) = w + y`. -/
@[simp, grind =]
theorem evenPolarizationEquiv_apply (P : SpinPolarizationData Q) (hline : P.line = ⊥)
    (xy : P.W × P.W') : P.evenPolarizationEquiv hline xy = (xy.1 : V) + (xy.2 : V) :=
  (rfl)

/-- Explicit inverse formula for `evenPolarizationEquiv`. -/
theorem evenPolarizationEquiv_symm_apply (P : SpinPolarizationData Q) (hline : P.line = ⊥)
    (v : V) : (P.evenPolarizationEquiv hline).symm v = (P.decompositionEquiv.symm v).1 :=
  (rfl)

/-- Inverse evaluation `(evenPolarizationEquiv hline).symm (w + y) = (w, y)`. -/
@[simp, grind =]
theorem evenPolarizationEquiv_symm_apply_add (P : SpinPolarizationData Q) (hline : P.line = ⊥)
    (w : P.W) (y : P.W') :
    (P.evenPolarizationEquiv hline).symm ((w : V) + (y : V)) = (w, y) :=
  (P.evenPolarizationEquiv hline).symm_apply_apply (w, y)

/-- The **interleaved symplectic basis** `(e₀, f₀, …, e_{l-1}, f_{l-1})` of `V` attached to an
even polarization `P : SpinPolarizationData Q` (`P.line = ⊥`) and an ordered basis
`e : Module.Basis (Fin l) K P.W`, mapping `2 * i ↦ e i` and `2 * i + 1 ↦ P.dualBasis e i`. -/
noncomputable def interleavedBasis (P : SpinPolarizationData Q) (hline : P.line = ⊥) {l : ℕ}
    (e : Module.Basis (Fin l) K P.W) : Module.Basis (Fin (2 * l)) K V :=
  ((e.prod (P.dualBasis e)).map (P.evenPolarizationEquiv hline)).reindex (interleaveFinEquiv l)

/-- Defining formula for `SpinPolarizationData.interleavedBasis`. -/
theorem interleavedBasis_def (P : SpinPolarizationData Q) (hline : P.line = ⊥) {l : ℕ}
    (e : Module.Basis (Fin l) K P.W) :
    P.interleavedBasis hline e =
      ((e.prod (P.dualBasis e)).map (P.evenPolarizationEquiv hline)).reindex
        (interleaveFinEquiv l) :=
  (rfl)

/-- Even-indexed vector `interleavedBasis hline e (2 * i) = e i`. -/
@[simp, grind =]
theorem interleavedBasis_two_mul (P : SpinPolarizationData Q) (hline : P.line = ⊥) {l : ℕ}
    (e : Module.Basis (Fin l) K P.W) (i : Fin l) :
    P.interleavedBasis hline e ⟨2 * i.1, by omega⟩ = (e i : V) := by
  rw [interleavedBasis_def, Module.Basis.reindex_apply, interleaveFinEquiv_symm_two_mul]
  simp

/-- Odd-indexed vector `interleavedBasis hline e (2 * i + 1) = P.dualBasis e i`. -/
@[simp, grind =]
theorem interleavedBasis_two_mul_add_one (P : SpinPolarizationData Q) (hline : P.line = ⊥) {l : ℕ}
    (e : Module.Basis (Fin l) K P.W) (i : Fin l) :
    P.interleavedBasis hline e ⟨2 * i.1 + 1, by omega⟩ = (P.dualBasis e i : V) := by
  rw [interleavedBasis_def, Module.Basis.reindex_apply, interleaveFinEquiv_symm_two_mul_add_one]
  simp

end InterleavedBasis

end SpinPolarizationData

section PatodiTheorem

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V}

private noncomputable def patodiFactor (P : SpinPolarizationData Q) {l : ℕ}
    (e : Module.Basis (Fin l) K P.W) (a c : Bool) (i : Fin l) : CliffordAlgebra Q :=
  (if a then CliffordAlgebra.ι Q (e i : V) else 1) *
    (if c then CliffordAlgebra.ι Q (P.dualBasis e i : V) else 1)

private noncomputable def patodiMonomial (P : SpinPolarizationData Q) {l : ℕ}
    (e : Module.Basis (Fin l) K P.W) (a c : Fin l → Bool) : CliffordAlgebra Q :=
  (List.ofFn fun i : Fin l ↦ patodiFactor P e (a i) (c i) i).prod

private lemma finRange_two_mul_eq_flatMap (l : ℕ) :
    List.finRange (2 * l) =
      (List.finRange l).flatMap
        (fun i : Fin l ↦ [⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩]) := by
  have hstep : ∀ k : ℕ,
      ((List.finRange k).flatMap fun i : Fin k ↦ [2 * i.1, 2 * i.1 + 1]) =
        List.range (2 * k) := by
    intro k
    induction k with
    | zero => rfl
    | succ r ihr =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
      have hcast : (fun a : Fin r ↦ [2 * (a.castSucc).1, 2 * (a.castSucc).1 + 1]) =
          fun a : Fin r ↦ [2 * a.1, 2 * a.1 + 1] := rfl
      rw [hcast, ihr, List.flatMap_singleton]
      have hr : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
      rw [hr, List.range_succ, List.range_succ, List.append_assoc]
      rfl
  have hmapL : (List.finRange (2 * l)).map Fin.val = List.range (2 * l) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  have hmapR : ((List.finRange l).flatMap
      (fun i : Fin l ↦
        [(⟨2 * i.1, by omega⟩ : Fin (2 * l)), ⟨2 * i.1 + 1, by omega⟩])).map Fin.val =
      List.range (2 * l) := by
    rw [List.map_flatMap]
    exact hstep l
  exact List.map_injective_iff.mpr Fin.val_injective (hmapL.trans hmapR.symm)

private lemma sublist_finRange_eq_filter_toFinset {n : ℕ} {t : List (Fin n)}
    (ht : t.Sublist (List.finRange n)) :
    t = (List.finRange n).filter (· ∈ t.toFinset) := by
  have hlt_t : t.SortedLT := ((List.pairwise_lt_finRange n).sublist ht).sortedLT
  have hlt_f : ((List.finRange n).filter (· ∈ t.toFinset)).SortedLT :=
    ((List.pairwise_lt_finRange n).filter _).sortedLT
  exact hlt_t.eq_of_mem_iff hlt_f (by simp)

private lemma filter_interleavedBasis_prod_eq_patodiMonomial (P : SpinPolarizationData Q)
    (hline : P.line = ⊥) {l : ℕ} (e : Module.Basis (Fin l) K P.W)
    (S : Finset (Fin (2 * l))) :
    ((((List.finRange (2 * l)).filter (· ∈ S)).map
        (P.interleavedBasis hline e)).map (CliffordAlgebra.ι Q)).prod =
      patodiMonomial P e (fun i ↦ decide ((⟨2 * i.1, by omega⟩ : Fin (2 * l)) ∈ S))
        (fun i ↦ decide ((⟨2 * i.1 + 1, by omega⟩ : Fin (2 * l)) ∈ S)) := by
  rw [finRange_two_mul_eq_flatMap l, List.filter_flatMap, List.map_flatMap,
    List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map,
    patodiMonomial, List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  by_cases h0 : (⟨2 * i.1, by omega⟩ : Fin (2 * l)) ∈ S <;>
    by_cases h1 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * l)) ∈ S <;>
    simp [patodiFactor, h0, h1]

private lemma span_filter_basis_prod_eq_top {n : ℕ} (b : Module.Basis (Fin n) K V) :
    Submodule.span K
      (Set.range fun S : Finset (Fin n) ↦
        ((((List.finRange n).filter (· ∈ S)).map b).map (CliffordAlgebra.ι Q)).prod) = ⊤ := by
  have hspan : Submodule.span K {x : V | x ∈ (List.finRange n).map b} = ⊤ := by
    rw [← b.span_eq]
    congr 1
    ext x
    simp
  rw [eq_top_iff, ← CliffordAlgebra.span_prod_map_ι_sublist_eq_top (Q := Q) hspan]
  refine Submodule.span_mono ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨t, ht, rfl⟩ := List.sublist_map_iff.mp hw
  refine ⟨t.toFinset, ?_⟩
  dsimp only
  rw [← sublist_finRange_eq_filter_toFinset ht]

private lemma spinAction_patodiFactor_basis (P : SpinPolarizationData Q) {l : ℕ}
    (e : Module.Basis (Fin l) K P.W) (a c : Bool) (i : Fin l) (s : Finset (Fin l)) :
    ∃ (r : K) (t : Finset (Fin l)),
      spinAction Q P (patodiFactor P e a c i) (e.ExteriorAlgebra s) =
        r • e.ExteriorAlgebra t ∧
      (r = 0 ∨
        ((a = c → t = s ∧ (a = true → i ∈ s ∧ r = 1) ∧ (a = false → r = 1)) ∧
          (a ≠ c → (i ∈ t ↔ a = true) ∧ (i ∈ s ↔ c = true) ∧
            ∀ k : Fin l, k ≠ i → (k ∈ t ↔ k ∈ s)))) := by
  have hpair : P.pairingEquiv (P.dualBasis e i) = e.coord i := by
    rw [P.dualBasis_apply, P.pairingEquiv_dualVector]
  cases a <;> cases c
  · refine ⟨1, s, ?_, Or.inr ⟨fun _ ↦ ⟨rfl, fun h ↦ Bool.noConfusion h, fun _ ↦ rfl⟩,
      fun h ↦ absurd rfl h⟩⟩
    simp [patodiFactor]
  · by_cases hi : i ∈ s
    · refine ⟨(TauCeti.ExteriorAlgebra.basisEraseSign i s : ℤ), s.erase i, ?_,
        Or.inr ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ ⟨by simp, by simp [hi],
          fun k hk ↦ Finset.mem_erase.trans (and_iff_right hk)⟩⟩⟩
      simp only [patodiFactor, Bool.false_eq_true, ↓reduceIte, one_mul,
        spinAction_ι_contract, hpair, TauCeti.ExteriorAlgebra.contractLeft_coord_basis, hi,
        Units.smul_def, Int.cast_smul_eq_zsmul]
    · refine ⟨0, s, ?_, Or.inl rfl⟩
      simp [patodiFactor, hi]
  · by_cases hi : i ∈ s
    · refine ⟨0, s, ?_, Or.inl rfl⟩
      simp [patodiFactor, hi]
    · refine ⟨(TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) : ℤ), insert i s, ?_,
        Or.inr ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ ⟨by simp, by simp [hi],
          fun k hk ↦ Finset.mem_insert.trans (or_iff_right hk)⟩⟩⟩
      simp only [patodiFactor, ↓reduceIte, Bool.false_eq_true, mul_one,
        spinAction_ι_wedge, TauCeti.ExteriorAlgebra.ι_mul_basis, hi,
        Units.smul_def, Int.cast_smul_eq_zsmul]
  · by_cases hi : i ∈ s
    · refine ⟨1, s, ?_, Or.inr ⟨fun _ ↦ ⟨rfl, fun _ ↦ ⟨hi, rfl⟩, fun h ↦ Bool.noConfusion h⟩,
        fun h ↦ absurd rfl h⟩⟩
      rw [patodiFactor]
      simp only [↓reduceIte, map_mul, mul_apply_eq_comp, spinAction_ι_contract, hpair,
        spinAction_ι_wedge, one_smul]
      exact (TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis e i s).trans (ite_eq_left hi)
    · refine ⟨0, s, ?_, Or.inl rfl⟩
      rw [patodiFactor]
      simp only [↓reduceIte, map_mul, mul_apply_eq_comp, spinAction_ι_contract, hpair,
        spinAction_ι_wedge, zero_smul]
      exact (TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis e i s).trans (ite_eq_right hi)

private lemma spinAction_patodiMonomial_diag_apply (P : SpinPolarizationData Q) {l : ℕ}
    (e : Module.Basis (Fin l) K P.W) (a : Fin l → Bool) (s : Finset (Fin l)) :
    spinAction Q P (patodiMonomial P e a a) (e.ExteriorAlgebra s) =
      if (∀ i : Fin l, a i = true → i ∈ s) then e.ExteriorAlgebra s else 0 := by
  rcases subsingleton_or_nontrivial K with _ | _
  · have : Subsingleton (ExteriorAlgebra K P.W) := Module.subsingleton K _
    exact Subsingleton.elim _ _
  have hlist : ∀ (L : List (Fin l)),
      spinAction Q P (L.map fun i ↦ patodiFactor P e (a i) (a i) i).prod (e.ExteriorAlgebra s) =
        if (∀ i ∈ L, a i = true → i ∈ s) then e.ExteriorAlgebra s else 0 := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, ih]
      by_cases hL : ∀ j ∈ L, a j = true → j ∈ s
      · rw [ite_eq_left hL]
        obtain ⟨r, t, hrt, hprop⟩ := spinAction_patodiFactor_basis P e (a i) (a i) i s
        rw [hrt]
        rcases hprop with rfl | ⟨heq, _⟩
        · have hnot : ¬ (a i = true → i ∈ s) := by
            intro hai
            cases hai_val : a i
            · have h1 : spinAction Q P (patodiFactor P e false false i) (e.ExteriorAlgebra s) =
                  e.ExteriorAlgebra s := by simp [patodiFactor]
              rw [hai_val, zero_smul] at hrt
              exact e.ExteriorAlgebra.ne_zero s (h1.symm.trans hrt)
            · have hpair : P.pairingEquiv (P.dualBasis e i) = e.coord i := by
                rw [P.dualBasis_apply, P.pairingEquiv_dualVector]
              have h1 : spinAction Q P (patodiFactor P e true true i) (e.ExteriorAlgebra s) =
                  e.ExteriorAlgebra s := by
                rw [patodiFactor]
                simp only [↓reduceIte, map_mul, mul_apply_eq_comp, spinAction_ι_contract, hpair,
                  spinAction_ι_wedge]
                exact (TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis e i s).trans
                  (ite_eq_left (hai hai_val))
              rw [hai_val, zero_smul] at hrt
              exact e.ExteriorAlgebra.ne_zero s (h1.symm.trans hrt)
          rw [zero_smul, ite_eq_right]
          intro hall
          exact hnot (hall i List.mem_cons_self)
        · obtain ⟨rfl, htrue, hfalse⟩ := heq rfl
          cases hai : a i
          · rw [hfalse hai, one_smul, ite_eq_left]
            intro j hj hj_true
            rcases List.mem_cons.mp hj with rfl | hjL
            · rw [hai] at hj_true; exact Bool.noConfusion hj_true
            · exact hL j hjL hj_true
          · obtain ⟨his, rfl⟩ := htrue hai
            rw [one_smul, ite_eq_left]
            intro j hj hj_true
            rcases List.mem_cons.mp hj with rfl | hjL
            · exact his
            · exact hL j hjL hj_true
      · rw [ite_eq_right hL, map_zero, ite_eq_right]
        intro hall
        exact hL fun j hj ↦ hall j (List.mem_cons_of_mem i hj)
  rw [patodiMonomial, List.ofFn_eq_map]
  simpa only [List.mem_finRange, forall_true_left] using hlist (List.finRange l)

private lemma spinAction_patodiMonomial_offDiag_repr_eq_zero (P : SpinPolarizationData Q) {l : ℕ}
    (e : Module.Basis (Fin l) K P.W) {a c : Fin l → Bool} {i₀ : Fin l} (hne : a i₀ ≠ c i₀)
    (s : Finset (Fin l)) :
    e.ExteriorAlgebra.repr
      (CliffordAlgebra.involute (Q := (0 : QuadraticForm K P.W))
        (spinAction Q P (patodiMonomial P e a c) (e.ExteriorAlgebra s))) s = 0 := by
  have hlist : ∀ (L : List (Fin l)), L.Nodup →
      ∃ (r : K) (t : Finset (Fin l)),
        spinAction Q P (L.map fun i ↦ patodiFactor P e (a i) (c i) i).prod
          (e.ExteriorAlgebra s) = r • e.ExteriorAlgebra t ∧
        (r = 0 ∨
          ((∀ i ∈ L, a i ≠ c i → (i ∈ t ↔ a i = true) ∧ (i ∈ s ↔ c i = true)) ∧
            (∀ k : Fin l, k ∉ L → (k ∈ t ↔ k ∈ s)))) := by
    intro L hnodup
    induction L with
    | nil => exact ⟨1, s, by simp, Or.inr ⟨by simp, by simp⟩⟩
    | cons j L ih =>
      obtain ⟨hjL, hnodupL⟩ := List.nodup_cons.mp hnodup
      obtain ⟨r₁, t₁, hr₁, hprop₁⟩ := ih hnodupL
      rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, hr₁, map_smul]
      rcases hprop₁ with rfl | ⟨hdiff₁, hout₁⟩
      · exact ⟨0, s, by simp, Or.inl rfl⟩
      · obtain ⟨r₂, t₂, hr₂, hprop₂⟩ := spinAction_patodiFactor_basis P e (a j) (c j) j t₁
        rw [hr₂, smul_smul]
        rcases hprop₂ with rfl | ⟨heq₂, hne₂⟩
        · exact ⟨0, t₂, by rw [mul_zero, zero_smul], Or.inl rfl⟩
        · refine ⟨r₁ * r₂, t₂, rfl, Or.inr ⟨fun i hi hne_i ↦ ?_, fun k hk ↦ ?_⟩⟩
          · rcases List.mem_cons.mp hi with rfl | hiL
            · obtain ⟨hjt₂, hjt₁, _⟩ := hne₂ hne_i
              exact ⟨hjt₂, (hout₁ i hjL).symm.trans hjt₁⟩
            · have hij : i ≠ j := fun h ↦ hjL (h ▸ hiL)
              by_cases hj_eq : a j = c j
              · obtain ⟨rfl, _⟩ := heq₂ hj_eq
                exact hdiff₁ i hiL hne_i
              · obtain ⟨_, _, hother⟩ := hne₂ hj_eq
                exact ⟨(hother i hij).trans (hdiff₁ i hiL hne_i).1, (hdiff₁ i hiL hne_i).2⟩
          · have hkj : k ≠ j := fun h ↦ hk (h ▸ List.mem_cons_self)
            have hkL : k ∉ L := fun h ↦ hk (List.mem_cons_of_mem j h)
            by_cases hj_eq : a j = c j
            · obtain ⟨rfl, _⟩ := heq₂ hj_eq
              exact hout₁ k hkL
            · obtain ⟨_, _, hother⟩ := hne₂ hj_eq
              exact (hother k hkj).trans (hout₁ k hkL)
  obtain ⟨r, t, hrt, hprop⟩ := hlist (List.finRange l) (List.nodup_finRange l)
  rw [patodiMonomial, List.ofFn_eq_map, hrt, map_smul, TauCeti.ExteriorAlgebra.involute_basis,
    smul_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rcases hprop with rfl | ⟨hdiff, _⟩
  · simp
  · obtain ⟨ht_i₀, hs_i₀⟩ := hdiff i₀ (List.mem_finRange i₀) hne
    have hts : t ≠ s := by
      intro heq
      subst heq
      cases ha : a i₀ <;> cases hc : c i₀
      · exact hne (ha.trans hc.symm)
      · exact absurd (hs_i₀.mpr hc) (by simpa [ha] using ht_i₀.mp)
      · exact absurd (ht_i₀.mpr ha) (by simpa [hc] using hs_i₀.mp)
      · exact hne (ha.trans hc.symm)
    rw [e.ExteriorAlgebra.repr_self, Finsupp.single_eq_of_ne hts.symm, mul_zero]

private lemma sum_subset_alternating_eq_ite {l : ℕ} (I : Finset (Fin l)) :
    (∑ s : Finset (Fin l), if I ⊆ s then (-1 : K) ^ s.card else 0) =
      if I = Finset.univ then (-1 : K) ^ l else 0 := by
  by_cases hI : I = Finset.univ
  · subst hI
    rw [ite_eq_left rfl, Finset.sum_eq_single Finset.univ]
    · simp
    · intro s _ hs
      exact ite_eq_right fun hsub ↦ hs (Finset.univ_subset_iff.mp hsub)
    · simp
  · rw [ite_eq_right hI]
    obtain ⟨i₀, _, hi₀⟩ : ∃ i₀ ∈ (Finset.univ : Finset (Fin l)), i₀ ∉ I := by
      by_contra! hall
      exact hI (Finset.eq_univ_iff_forall.mpr fun x ↦ hall x (Finset.mem_univ x))
    let flip (s : Finset (Fin l)) : Finset (Fin l) :=
      if i₀ ∈ s then s.erase i₀ else insert i₀ s
    refine Finset.sum_involution (fun s _ ↦ flip s) (fun s _ ↦ ?_)
      (fun s _ _ hfp ↦ ?_) (fun _ _ ↦ Finset.mem_univ _) (fun s _ ↦ ?_)
    · have hsub_iff : I ⊆ flip s ↔ I ⊆ s := by
        dsimp only [flip]
        split_ifs with hs
        · refine ⟨fun h x hx ↦ (Finset.mem_erase.mp (h hx)).2,
            fun h x hx ↦ Finset.mem_erase.mpr ⟨fun hx0 ↦ hi₀ (hx0 ▸ hx), h hx⟩⟩
        · refine ⟨fun h x hx ↦
              (Finset.mem_insert.mp (h hx)).resolve_left (fun hx0 ↦ hi₀ (hx0 ▸ hx)),
            fun h x hx ↦ Finset.mem_insert_of_mem (h hx)⟩
      by_cases hsub : I ⊆ s
      · rw [ite_eq_left hsub, ite_eq_left (hsub_iff.mpr hsub)]
        dsimp only [flip]
        split_ifs with hs
        · have hcard : s.card = (s.erase i₀).card + 1 := (Finset.card_erase_add_one hs).symm
          rw [hcard, pow_succ]; ring
        · rw [Finset.card_insert_of_notMem hs, pow_succ]; ring
      · rw [ite_eq_right hsub, ite_eq_right (mt hsub_iff.mp hsub), add_zero]
    · dsimp only [flip] at hfp
      split_ifs at hfp with hs
      · exact Finset.notMem_erase i₀ s (hfp.symm ▸ hs)
      · exact hs (hfp.symm ▸ Finset.mem_insert_self i₀ s)
    · by_cases hs : i₀ ∈ s
      · calc
          flip (flip s) = flip (s.erase i₀) := congrArg flip (ite_eq_left hs)
          _ = insert i₀ (s.erase i₀) := ite_eq_right (Finset.notMem_erase i₀ s)
          _ = s := Finset.insert_erase hs
      · calc
          flip (flip s) = flip (insert i₀ s) := congrArg flip (ite_eq_right hs)
          _ = (insert i₀ s).erase i₀ := ite_eq_left (Finset.mem_insert_self i₀ s)
          _ = s := Finset.erase_insert hs

variable (P : SpinPolarizationData Q)

/-- **Patodi's Chirality Supertrace Theorem**: over an arbitrary commutative ring `K`, for any even
polarization `P : SpinPolarizationData Q` (`P.line = ⊥`) and any basis
`e : Module.Basis (Fin l) K P.W`, the exterior operator supertrace of the Fock action
`spinAction Q P x` equals `(-1) ^ l` times the Berezin–Clifford integral in
`P.interleavedBasis hline e` for every `x : CliffordAlgebra Q`. -/
theorem operatorSupertrace_spinAction_eq_berezinIntegral
    (hline : P.line = ⊥) {l : ℕ} (e : Module.Basis (Fin l) K P.W) (x : CliffordAlgebra Q) :
    ExteriorAlgebra.operatorSupertrace (spinAction Q P x) =
      (-1 : K) ^ l * CliffordAlgebra.berezinIntegral Q (P.interleavedBasis hline e) x := by
  let b := P.interleavedBasis hline e
  let lhs : CliffordAlgebra Q →ₗ[K] K :=
    ExteriorAlgebra.operatorSupertrace ∘ₗ (spinAction Q P).toLinearMap
  let rhs : CliffordAlgebra Q →ₗ[K] K :=
    (-1 : K) ^ l • CliffordAlgebra.berezinIntegral Q b
  suffices hker : Submodule.span K
      (Set.range fun S : Finset (Fin (2 * l)) ↦
        ((((List.finRange (2 * l)).filter (· ∈ S)).map b).map (CliffordAlgebra.ι Q)).prod) ≤
        LinearMap.ker (lhs - rhs) by
    rw [span_filter_basis_prod_eq_top b, top_le_iff, LinearMap.ker_eq_top] at hker
    simpa only [lhs, rhs, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply,
      smul_eq_mul] using LinearMap.congr_fun (sub_eq_zero.mp hker) x
  rw [Submodule.span_le]
  rintro _ ⟨S, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  let a : Fin l → Bool := fun i ↦ decide ((⟨2 * i.1, by omega⟩ : Fin (2 * l)) ∈ S)
  let c : Fin l → Bool := fun i ↦ decide ((⟨2 * i.1 + 1, by omega⟩ : Fin (2 * l)) ∈ S)
  have hmon : ((((List.finRange (2 * l)).filter (· ∈ S)).map b).map (CliffordAlgebra.ι Q)).prod =
      patodiMonomial P e a c :=
    filter_interleavedBasis_prod_eq_patodiMonomial P hline e S
  have hrhs :
      rhs ((((List.finRange (2 * l)).filter (· ∈ S)).map b).map (CliffordAlgebra.ι Q)).prod =
        if S = Finset.univ then (-1 : K) ^ l else 0 := by
    simp only [rhs, LinearMap.smul_apply, smul_eq_mul]
    by_cases hS : S = Finset.univ
    · subst hS
      have hfilter : (List.finRange (2 * l)).filter (· ∈ (Finset.univ : Finset (Fin (2 * l)))) =
          List.finRange (2 * l) := by simp
      rw [ite_eq_left rfl, hfilter, ← List.ofFn_eq_map, List.map_ofFn,
        CliffordAlgebra.berezinIntegral_ofFn_basis, mul_one]
    · rw [ite_eq_right hS]
      have hssub : S ⊂ Finset.univ := ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hS⟩
      have hcard : S.card < 2 * l := by
        simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hssub
      have hlen : (((List.finRange (2 * l)).filter (· ∈ S)).map b).length ≤ S.card := by
        have hperm : ((List.finRange (2 * l)).filter (· ∈ S)).toFinset = S := by ext k; simp
        have hcard_eq : ((List.finRange (2 * l)).filter (· ∈ S)).length = S.card := by
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), hperm]
        rw [List.length_map, hcard_eq]
      rw [CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration Q b hcard
        (CliffordAlgebra.prod_map_ι_mem_filtration Q hlen), mul_zero]
  rw [hrhs]
  simp only [lhs, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [hmon, ExteriorAlgebra.operatorSupertrace_apply,
    LinearMap.trace_eq_matrix_trace K e.ExteriorAlgebra, Matrix.trace]
  by_cases hac : a = c
  · rw [← hac]
    let I : Finset (Fin l) := Finset.univ.filter fun i ↦ a i = true
    have hdiag (s : Finset (Fin l)) :
        LinearMap.toMatrix e.ExteriorAlgebra e.ExteriorAlgebra
          ((CliffordAlgebra.involute (Q := (0 : QuadraticForm K P.W))).toLinearMap ∘ₗ
            spinAction Q P (patodiMonomial P e a a)) s s =
          if I ⊆ s then (-1 : K) ^ s.card else 0 := by
      rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        spinAction_patodiMonomial_diag_apply]
      have hsub : (∀ i : Fin l, a i = true → i ∈ s) ↔ I ⊆ s := by
        simp [I, Finset.subset_iff]
      by_cases hs : I ⊆ s
      · rw [ite_eq_left (hsub.mpr hs), ite_eq_left hs, TauCeti.ExteriorAlgebra.involute_basis,
          map_smul, Finsupp.smul_apply, e.ExteriorAlgebra.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      · rw [ite_eq_right (mt hsub.mp hs), ite_eq_right hs, map_zero, map_zero, Finsupp.zero_apply]
    have hIuniv : I = Finset.univ ↔ S = Finset.univ := by
      rw [Finset.eq_univ_iff_forall, Finset.eq_univ_iff_forall]
      refine ⟨fun hI k ↦ ?_, fun hS i ↦ ?_⟩
      · have hi : (⟨k.1 / 2, by omega⟩ : Fin l) ∈ I := hI ⟨k.1 / 2, by omega⟩
        have hai : a ⟨k.1 / 2, by omega⟩ = true := (Finset.mem_filter.mp hi).2
        by_cases hk : k.1 % 2 = 0
        · have heven : (⟨2 * (k.1 / 2), by omega⟩ : Fin (2 * l)) = k :=
            Fin.ext (by dsimp only; omega)
          exact heven ▸ of_decide_eq_true hai
        · have hci : c ⟨k.1 / 2, by omega⟩ = true := hac ▸ hai
          have hodd : (⟨2 * (k.1 / 2) + 1, by omega⟩ : Fin (2 * l)) = k :=
            Fin.ext (by dsimp only; omega)
          exact hodd ▸ of_decide_eq_true hci
      · simp [I, a, hS]
    simp_rw [Matrix.diag_apply, hdiag]
    rw [sum_subset_alternating_eq_ite I]
    by_cases hS : S = Finset.univ
    · rw [ite_eq_left (hIuniv.mpr hS), ite_eq_left hS]
    · rw [ite_eq_right (mt hIuniv.mp hS), ite_eq_right hS]
  · have hne_univ : S ≠ Finset.univ := by
      intro hS
      apply hac
      funext i
      simp [a, c, hS]
    rw [ite_eq_right hne_univ]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin l, a i₀ ≠ c i₀ := by
      by_contra! hall
      exact hac (funext hall)
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
    exact spinAction_patodiMonomial_offDiag_repr_eq_zero P e hi₀ s

/-- **Sub-top filtration vanishing of the spinor operator supertrace**: for any `x ∈ filtration Q k`
with `k < 2 * l`, `ExteriorAlgebra.operatorSupertrace (spinAction Q P x) = 0`. -/
theorem operatorSupertrace_spinAction_eq_zero_of_mem_filtration
    (hline : P.line = ⊥) {l k : ℕ} (e : Module.Basis (Fin l) K P.W) (hk : k < 2 * l)
    {x : CliffordAlgebra Q} (hx : x ∈ CliffordAlgebra.filtration Q k) :
    ExteriorAlgebra.operatorSupertrace (spinAction Q P x) = 0 := by
  rw [operatorSupertrace_spinAction_eq_berezinIntegral P hline e x,
    CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration Q (P.interleavedBasis hline e) hk hx,
    mul_zero]

/-- **Top-degree evaluation of Patodi's chirality supertrace**: on the ordered product
`∏ i : Fin l, ι Q (e i) * ι Q (P.dualBasis e i)`, the exterior operator supertrace evaluates to
`(-1 : K) ^ l`. -/
theorem operatorSupertrace_spinAction_prod_basis_mul_dualBasis
    (hline : P.line = ⊥) {l : ℕ} (e : Module.Basis (Fin l) K P.W) :
    ExteriorAlgebra.operatorSupertrace
        (spinAction Q P
          (List.ofFn fun i : Fin l ↦
            CliffordAlgebra.ι Q (e i : V) *
              CliffordAlgebra.ι Q (P.dualBasis e i : V)).prod) =
      (-1 : K) ^ l := by
  have huniv := filter_interleavedBasis_prod_eq_patodiMonomial P hline e Finset.univ
  have hfilter : (List.finRange (2 * l)).filter (· ∈ (Finset.univ : Finset (Fin (2 * l)))) =
      List.finRange (2 * l) := by simp
  rw [hfilter, ← List.ofFn_eq_map, List.map_ofFn] at huniv
  have hprod : (List.ofFn fun i : Fin l ↦
      CliffordAlgebra.ι Q (e i : V) * CliffordAlgebra.ι Q (P.dualBasis e i : V)).prod =
      (List.ofFn (CliffordAlgebra.ι Q ∘ P.interleavedBasis hline e)).prod := by
    simpa [patodiMonomial, patodiFactor] using huniv.symm
  rw [hprod, operatorSupertrace_spinAction_eq_berezinIntegral P hline e,
    CliffordAlgebra.berezinIntegral_ofFn_basis, mul_one]

/-- **Nontrivial Patodi supertrace witness**: over any nontrivial commutative ring `K` and any
even polarization `P` with a basis `e : Module.Basis (Fin 1) K P.W`, the operator supertrace of
`spinAction Q P` vanishes on `1` (positive vanishing witness) and evaluates to `-1 ≠ 0` on
`ι Q (e 0) * ι Q (P.dualBasis e 0)` (nonzero top-degree witness). -/
theorem operatorSupertrace_spinAction_fin_one_witness [Nontrivial K]
    (P : SpinPolarizationData Q) (hline : P.line = ⊥) (e : Module.Basis (Fin 1) K P.W) :
    ExteriorAlgebra.operatorSupertrace (spinAction Q P 1) = 0 ∧
      ExteriorAlgebra.operatorSupertrace
        (spinAction Q P
          (CliffordAlgebra.ι Q (e 0 : V) * CliffordAlgebra.ι Q (P.dualBasis e 0 : V))) = -1 ∧
      ExteriorAlgebra.operatorSupertrace
        (spinAction Q P
          (CliffordAlgebra.ι Q (e 0 : V) * CliffordAlgebra.ι Q (P.dualBasis e 0 : V))) ≠ 0 := by
  have h1 : ExteriorAlgebra.operatorSupertrace (spinAction Q P 1) = 0 := by
    rw [← RingHom.map_one (algebraMap K (CliffordAlgebra Q))]
    exact operatorSupertrace_spinAction_eq_zero_of_mem_filtration P hline e (k := 0) (by omega)
      (CliffordAlgebra.algebraMap_mem_filtration Q 1 0)
  have htop : ExteriorAlgebra.operatorSupertrace
      (spinAction Q P
        (CliffordAlgebra.ι Q (e 0 : V) * CliffordAlgebra.ι Q (P.dualBasis e 0 : V))) = -1 := by
    simpa [List.ofFn_succ] using
      operatorSupertrace_spinAction_prod_basis_mul_dualBasis P hline e
  exact ⟨h1, htop, by rw [htop]; exact neg_ne_zero.mpr one_ne_zero⟩

end PatodiTheorem

end TauCeti
