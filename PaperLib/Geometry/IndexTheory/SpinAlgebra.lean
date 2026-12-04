/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinTrace
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div

/-!
# Clifford Casimir Operator and Inner Derivation Solver on Chiral Spinors

Develops the basis-independent Casimir operator `cliffordCasimir` and explicit Lagrange
interpolation polynomial `derivationPolyn` on `End_ℂ((Spos ×ᵇ Sneg) x)`, proving that any odd
`ℂ`-linear map `Φ : T_x M → End_ℂ(S_x)` satisfying `Φ(u) c(u) + c(u) Φ(u) = 0` is realized
as the commutator `Φ(v) = [B, c(v)]` for an explicit even traceless `B : End_ℂ(S_x)`.

## Main declarations

- `TauCeti.OrthonormalBasis.sum_bilin_eq`: basis-independence of the metric trace of a bilinear
  map.
- `TauCeti.cliffordCasimir`: the basis-independent Casimir endomorphism
  `Z ↦ ∑ a, c(e_a) ∘ Z ∘ c(e_a)` on `End_ℂ((Spos ×ᵇ Sneg) x)`.
- `TauCeti.derivationPolyn`: explicit real interpolation polynomial on eigenvalues of
  `cliffordCasimir` on even nonzero Clifford masks.
- `TauCeti.cliffordDerivationPotential`: explicit even traceless potential `B` solving
  `[B, c(v)] = Φ(v)`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

open TauCeti

namespace IndexTheory

section OrthonormalTrace

/-- The metric trace `∑ a, B (e a) (e a)` of a real bilinear map is independent of the choice of
orthonormal basis. -/
theorem OrthonormalBasis.sum_bilin_eq {ι V W : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (e e' : OrthonormalBasis ι ℝ V) (B : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    ∑ a : ι, B (e a) (e a) = ∑ b : ι, B (e' b) (e' b) := by
  classical
  have hexp1 : ∀ a : ι, B (e a) (e a) =
      ∑ b : ι, ∑ c : ι,
        (⟪e' b, e a⟫_ℝ * ⟪e' c, e a⟫_ℝ) • B (e' b) (e' c) := fun a ↦ by
    have hrepr : e a = ∑ b : ι, ⟪e' b, e a⟫_ℝ • e' b := by
      conv_lhs => rw [← e'.sum_repr (e a)]
      simp only [OrthonormalBasis.repr_apply_apply]
    calc B (e a) (e a)
        = B (∑ b, ⟪e' b, e a⟫_ℝ • e' b) (e a) := by nth_rw 1 [hrepr]
      _ = ∑ b, ⟪e' b, e a⟫_ℝ • B (e' b) (e a) := by
            simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      _ = ∑ b, ⟪e' b, e a⟫_ℝ • B (e' b) (∑ c, ⟪e' c, e a⟫_ℝ • e' c) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            congr 2
      _ = ∑ b, ∑ c, (⟪e' b, e a⟫_ℝ * ⟪e' c, e a⟫_ℝ) • B (e' b) (e' c) := by
            simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  simp_rw [hexp1]
  rw [Finset.sum_comm]
  have hswap : (∑ b : ι, ∑ a : ι, ∑ c : ι,
        (⟪e' b, e a⟫_ℝ * ⟪e' c, e a⟫_ℝ) • B (e' b) (e' c)) =
      ∑ b : ι, ∑ c : ι,
        (∑ a : ι, ⟪e' b, e a⟫_ℝ * ⟪e' c, e a⟫_ℝ) • B (e' b) (e' c) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_smul]
  rw [hswap]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hparse : ∀ c : ι,
      (∑ a : ι, ⟪e' b, e a⟫_ℝ * ⟪e' c, e a⟫_ℝ) = if c = b then 1 else 0 := by
    intro c
    have h1 : ∀ a : ι,
        ⟪e' b, e a⟫_ℝ * ⟪e' c, e a⟫_ℝ = ⟪e' b, e a⟫_ℝ * ⟪e a, e' c⟫_ℝ :=
      fun a ↦ by rw [real_inner_comm (e' c) (e a)]
    simp_rw [h1, e.sum_inner_mul_inner]
    split_ifs with hcb
    · rw [hcb, real_inner_self_eq_norm_sq, e'.orthonormal.1 b, one_pow]
    · rw [real_inner_comm, e'.orthonormal.2 hcb]
  simp_rw [hparse, ite_smul, one_smul, zero_smul]
  simp

end OrthonormalTrace

section CliffordAlgebra

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {o : Manifold.Orientation I M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos I]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg I]
  {Dpos :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fpos, Spos⟯
      Cₛ^∞⟮I; Fneg, Sneg⟯ 1}
  {Dneg :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; Fneg, Sneg⟯
      Cₛ^∞⟮I; Fpos, Spos⟯ 1}

private theorem id_mul_clm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : V →L[ℂ] V) : ContinuousLinearMap.id ℂ V * T = T :=
  ContinuousLinearMap.id_comp T

private theorem mul_id_clm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : V →L[ℂ] V) : T * ContinuousLinearMap.id ℂ V = T :=
  ContinuousLinearMap.comp_id T

/-- Pointwise bilinear map `(u, v) ↦ c(u) ∘ Z ∘ c(v)` used to define the basis-independent
Clifford Casimir operator. -/
private def cliffordCasimirBilin (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (Z : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) where
  toFun u :=
    { toFun := fun v ↦ (chiralClifford hD x u).comp (Z.comp (chiralClifford hD x v))
      map_add' := fun v₁ v₂ ↦ by
        rw [map_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add]
      map_smul' := fun r v ↦ by
        rw [map_smul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul,
          RingHom.id_apply] }
  map_add' u₁ u₂ := by
    refine LinearMap.ext fun v ↦ ContinuousLinearMap.ext fun s ↦ ?_
    simp [map_add, add_apply]
  map_smul' r u := by
    refine LinearMap.ext fun v ↦ ContinuousLinearMap.ext fun s ↦ ?_
    simp [map_smul, smul_apply]

/-- Sum `∑ a, c(e_a) ∘ Z ∘ c(e_a)` in a chosen orthonormal basis `e`. -/
def cliffordCasimirIn (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x)) :
    ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) →L[ℂ]
      ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
  let _ : FiniteDimensional ℂ ((Spos ×ᵇ Sneg) x) :=
    VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
  let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    ContinuousLinearMap.toNormedSpace
  LinearMap.toContinuousLinearMap
    { toFun := fun Z ↦
        ∑ a : Fin (4 * (k + 1)),
          (chiralClifford hD x (e a)).comp (Z.comp (chiralClifford hD x (e a)))
      map_add' := fun Z₁ Z₂ ↦ by
        simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
          Finset.sum_add_distrib]
      map_smul' := fun c Z ↦ by
        simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          Finset.smul_sum, RingHom.id_apply] }

@[simp] theorem cliffordCasimirIn_apply (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (Z : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :
    cliffordCasimirIn hD x e Z =
      ∑ a : Fin (4 * (k + 1)),
        (chiralClifford hD x (e a)).comp (Z.comp (chiralClifford hD x (e a))) := by
  simp only [cliffordCasimirIn, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]

theorem cliffordCasimirIn_eq (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e e' : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (Z : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :
    cliffordCasimirIn hD x e Z = cliffordCasimirIn hD x e' Z := by
  simp only [cliffordCasimirIn_apply]
  exact OrthonormalBasis.sum_bilin_eq e e' (cliffordCasimirBilin hD x Z)

private noncomputable def stdTangentBasis (o : Manifold.Orientation I M (Fin (4 * (k + 1))))
    (x : M) : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x) :=
  (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr (by rw [TauCeti.finrank_tangentSpace, ← o.card_eq, Fintype.card_fin]))

/-- Basis-independent **Clifford Casimir** operator `Z ↦ ∑ a, c(e_a) ∘ Z ∘ c(e_a)` on
`End_ℂ((Spos ×ᵇ Sneg) x)`. -/
def cliffordCasimir (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M) :
    ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) →L[ℂ]
      ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
  cliffordCasimirIn hD x (stdTangentBasis o x)

private theorem cliffordCasimir_apply (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (Z : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :
    cliffordCasimir hD x Z = cliffordCasimirIn hD x (stdTangentBasis o x) Z :=
  rfl

theorem cliffordCasimir_eq_sum (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (Z : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :
    cliffordCasimir hD x Z =
      ∑ a : Fin (4 * (k + 1)),
        (chiralClifford hD x (e a)).comp (Z.comp (chiralClifford hD x (e a))) := by
  rw [cliffordCasimir, cliffordCasimirIn_eq hD x _ e Z, cliffordCasimirIn_apply]

theorem trace_cliffordCasimir (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (Z : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :
    LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) (cliffordCasimir hD x Z).toLinearMap =
      -((4 * (k + 1) : ℂ)) * LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) Z.toLinearMap := by
  let e := stdTangentBasis o x
  rw [cliffordCasimir_eq_sum hD x e Z, ContinuousLinearMap.toLinearMap_sum, map_sum]
  have hterm : ∀ a : Fin (4 * (k + 1)),
      LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
        ((chiralClifford hD x (e a)).comp (Z.comp (chiralClifford hD x (e a)))).toLinearMap =
      -LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) Z.toLinearMap := by
    intro a
    change LinearMap.trace ℂ _
      ((chiralClifford hD x (e a)).toLinearMap *
        (Z.comp (chiralClifford hD x (e a))).toLinearMap) = _
    rw [LinearMap.trace_mul_comm]
    change LinearMap.trace ℂ _
      (Z.comp ((chiralClifford hD x (e a)).comp (chiralClifford hD x (e a)))).toLinearMap = _
    rw [chiralClifford_comp_self_of_norm_one hD x (e.orthonormal.1 a),
      ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.toLinearMap_neg, map_neg]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  ring

theorem cliffordCasimir_chiralCliffordMask (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (f : Fin (4 * (k + 1)) → Bool) :
    cliffordCasimir hD x (chiralCliffordMask hD x e f) =
      ((-1 : ℝ) ^ (Finset.univ.filter fun a ↦ f a = true).card *
        (2 * ((Finset.univ.filter fun a ↦ f a = true).card : ℝ) -
          (4 * (k + 1) : ℝ))) • chiralCliffordMask hD x e f := by
  rw [cliffordCasimir_eq_sum hD x e]
  set N : ℕ := (Finset.univ.filter fun a ↦ f a = true).card
  have hterm : ∀ a : Fin (4 * (k + 1)),
      (chiralClifford hD x (e a)).comp
        ((chiralCliffordMask hD x e f).comp (chiralClifford hD x (e a))) =
      (if f a then (-1 : ℝ) ^ N else (-1 : ℝ) ^ (N + 1)) • chiralCliffordMask hD x e f := by
    intro a
    have hcomm := chiralClifford_comm_chiralCliffordMask hD x e.orthonormal f a
    have hsq : chiralClifford hD x (e a) * chiralClifford hD x (e a) =
        -ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) :=
      chiralClifford_comp_self_of_norm_one hD x (e.orthonormal.1 a)
    change (chiralClifford hD x (e a) * chiralCliffordMask hD x e f) *
        chiralClifford hD x (e a) = _
    rw [hcomm, smul_mul_assoc, mul_assoc, hsq, mul_neg, mul_id_clm, smul_neg]
    by_cases hfa : f a = true
    · have hpos : 0 < N :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa⟩⟩
      simp only [hfa, ↓reduceIte]
      have hpow : -((-1 : ℝ) ^ (N - 1)) = (-1 : ℝ) ^ N := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hm, Nat.succ_sub_one, pow_succ', neg_one_mul]
      rw [← neg_smul, hpow]
    · have hfa' : f a = false := Bool.eq_false_iff.2 hfa
      simp only [hfa', Bool.false_eq_true, ↓reduceIte]
      rw [← neg_smul, pow_succ', neg_one_mul]
  simp_rw [hterm]
  rw [← Finset.sum_smul]
  congr 1
  have hsplit : ∑ a : Fin (4 * (k + 1)),
      (if f a = true then (-1 : ℝ) ^ N else (-1 : ℝ) ^ (N + 1)) =
      (N : ℝ) * (-1 : ℝ) ^ N + ((4 * (k + 1) - N : ℕ) : ℝ) * (-1 : ℝ) ^ (N + 1) := by
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul, N]
    have hcomp : (Finset.univ.filter fun a ↦ ¬ f a = true) =
        Finset.univ \ (Finset.univ.filter fun a ↦ f a = true) := by
      ext a; simp
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hle : N ≤ 4 * (k + 1) := by
    simpa [N] using (Finset.card_filter_le Finset.univ fun a : Fin (4 * (k + 1)) ↦ f a = true)
  rw [hsplit, Nat.cast_sub hle, pow_succ', neg_one_mul]
  push_cast
  ring

theorem spinChirality_comm_cliffordCasimir (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (Z : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x)
    (hZ : (spinChirality hD x).comp Z = Z.comp (spinChirality hD x)) :
    (spinChirality hD x).comp (cliffordCasimir hD x Z) =
      (cliffordCasimir hD x Z).comp (spinChirality hD x) := by
  let e := stdTangentBasis o x
  rw [cliffordCasimir_eq_sum hD x e Z]
  have hcomp_sum : ∀ s : Finset (Fin (4 * (k + 1))),
      ∀ F : Fin (4 * (k + 1)) → (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x,
        (spinChirality hD x).comp (∑ a ∈ s, F a) =
          ∑ a ∈ s, (spinChirality hD x).comp (F a) := fun s F ↦
    ContinuousLinearMap.ext fun v ↦ by simp only [ContinuousLinearMap.comp_apply, sum_apply,
      map_sum]
  have hsum_comp : ∀ s : Finset (Fin (4 * (k + 1))),
      ∀ F : Fin (4 * (k + 1)) → (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x,
        (∑ a ∈ s, F a).comp (spinChirality hD x) =
          ∑ a ∈ s, (F a).comp (spinChirality hD x) := fun s F ↦
    ContinuousLinearMap.ext fun v ↦ by simp only [ContinuousLinearMap.comp_apply, sum_apply]
  rw [hcomp_sum, hsum_comp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hc := spinChirality_comp_chiralClifford hD x (e a)
  calc
    (spinChirality hD x).comp
        ((chiralClifford hD x (e a)).comp (Z.comp (chiralClifford hD x (e a))))
      = ((spinChirality hD x).comp (chiralClifford hD x (e a))).comp
          (Z.comp (chiralClifford hD x (e a))) := rfl
    _ = -(((chiralClifford hD x (e a)).comp (spinChirality hD x)).comp
          (Z.comp (chiralClifford hD x (e a)))) := by
          rw [hc, ContinuousLinearMap.neg_comp]
    _ = -((chiralClifford hD x (e a)).comp
          (((spinChirality hD x).comp Z).comp (chiralClifford hD x (e a)))) := rfl
    _ = -((chiralClifford hD x (e a)).comp
          ((Z.comp (spinChirality hD x)).comp (chiralClifford hD x (e a)))) := by
          rw [hZ]
    _ = -((chiralClifford hD x (e a)).comp
          (Z.comp ((spinChirality hD x).comp (chiralClifford hD x (e a))))) := rfl
    _ = ((chiralClifford hD x (e a)).comp (Z.comp (chiralClifford hD x (e a)))).comp
          (spinChirality hD x) := by
          rw [hc, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_neg, neg_neg]
          rfl

/-- Explicit Lagrange interpolation polynomial evaluating to `(4 * (j + 1))⁻¹` on the
`cliffordCasimir` eigenvalue `4 * (j + 1) - 4 * (k + 1)` of every nonzero even Clifford mask
(`m = 2(j+1)` for `j : Fin (2 * k + 2)`), and to `0` at `-4 * (k + 1)` (`m = 0`). -/
def derivationPolyn (k : ℕ) : Polynomial ℝ :=
  ∑ j : Fin (2 * k + 2),
    (((4 * ((j : ℝ) + 1)) ^ 2)⁻¹) •
      ((Polynomial.X + Polynomial.C (4 * (k + 1 : ℝ))) *
        ∏ i ∈ Finset.univ.erase j,
          (4 * ((j : ℝ) - (i : ℝ)))⁻¹ •
            (Polynomial.X - Polynomial.C (4 * ((i : ℝ) + 1) - 4 * (k + 1 : ℝ))))

private lemma poly_eval_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℝ) (r : ℝ) :
    (∑ i ∈ s, f i).eval r = ∑ i ∈ s, (f i).eval r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma poly_eval_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℝ) (r : ℝ) :
    (∏ i ∈ s, f i).eval r = ∏ i ∈ s, (f i).eval r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, ih]

private lemma aeval_clm_eq_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] V) (p : Polynomial ℝ) (v : V) (μ : ℝ) (hL : L v = μ • v) :
    Polynomial.aeval L p v = (p.eval μ) • v := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, add_apply, Polynomial.eval_add, add_smul, ihp, ihq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    have hpow : (L ^ n) v = (μ ^ n) • v := by
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ihm,
          map_smul, hL, smul_smul, ← pow_succ]
    change ((a • (1 : V →L[ℝ] V)) * (L ^ n)) v = _
    rw [smul_mul_assoc, one_mul, smul_apply, hpow, smul_smul, mul_comm a (μ ^ n)]

private lemma derivationPolyn_eval_zero (k : ℕ) :
    (derivationPolyn k).eval (-(4 * (k + 1 : ℝ))) = 0 := by
  rw [derivationPolyn, poly_eval_finset_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, smul_eq_mul]
  have h0 : -(4 * (k + 1 : ℝ)) + 4 * (k + 1 : ℝ) = 0 := by ring
  rw [h0, zero_mul, mul_zero]

private lemma derivationPolyn_eval_even (k : ℕ) (j₀ : Fin (2 * k + 2)) :
    (derivationPolyn k).eval (4 * ((j₀ : ℝ) + 1) - 4 * (k + 1 : ℝ)) =
      (4 * ((j₀ : ℝ) + 1))⁻¹ := by
  rw [derivationPolyn, poly_eval_finset_sum]
  have hsingle : ∀ j : Fin (2 * k + 2),
      ((((4 * ((j : ℝ) + 1)) ^ 2)⁻¹) •
        ((Polynomial.X + Polynomial.C (4 * (k + 1 : ℝ))) *
          ∏ i ∈ Finset.univ.erase j,
            (4 * ((j : ℝ) - (i : ℝ)))⁻¹ •
              (Polynomial.X - Polynomial.C (4 * ((i : ℝ) + 1) - 4 * (k + 1 : ℝ))))).eval
          (4 * ((j₀ : ℝ) + 1) - 4 * (k + 1 : ℝ)) =
        if j = j₀ then (4 * ((j₀ : ℝ) + 1))⁻¹ else 0 := by
    intro j
    rw [Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, poly_eval_finset_prod, smul_eq_mul]
    simp only [Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      smul_eq_mul]
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceIte]
      have hadd : 4 * ((j : ℝ) + 1) - 4 * (k + 1 : ℝ) + 4 * (k + 1 : ℝ) =
          4 * ((j : ℝ) + 1) := by ring
      have hprod : ∏ i ∈ Finset.univ.erase j,
          (4 * ((j : ℝ) - (i : ℝ)))⁻¹ *
            (4 * ((j : ℝ) + 1) - 4 * (k + 1 : ℝ) -
              (4 * ((i : ℝ) + 1) - 4 * (k + 1 : ℝ))) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hne : (j : ℝ) - (i : ℝ) ≠ 0 := by
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          exact sub_ne_zero.mpr (Ne.symm (by exact_mod_cast Fin.val_ne_of_ne hij))
        have hdiff : 4 * ((j : ℝ) + 1) - 4 * (k + 1 : ℝ) -
            (4 * ((i : ℝ) + 1) - 4 * (k + 1 : ℝ)) = 4 * ((j : ℝ) - (i : ℝ)) := by ring
        rw [hdiff, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hne)]
      rw [hadd, hprod, mul_one, sq, mul_inv, mul_assoc,
        inv_mul_cancel₀ (by positivity), mul_one]
    · simp only [hj, ↓reduceIte]
      have hmem : j₀ ∈ Finset.univ.erase j :=
        Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩
      have hzero : ∏ i ∈ Finset.univ.erase j,
          (4 * ((j : ℝ) - (i : ℝ)))⁻¹ *
            (4 * ((j₀ : ℝ) + 1) - 4 * (k + 1 : ℝ) -
              (4 * ((i : ℝ) + 1) - 4 * (k + 1 : ℝ))) = 0 :=
        Finset.prod_eq_zero hmem (by ring)
      rw [hzero, mul_zero, mul_zero]
  simp_rw [hsingle]
  simp

/-- Potential `B` associated to a linear map `Φ : T_x M → End_ℂ(S_x)`: evaluates
`derivationPolyn k` at `cliffordCasimir hD x` on `- ∑ a, Φ (e a) ∘ c(e a)`. -/
def cliffordDerivationPotential (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (Φ : TangentSpace I x →ₗ[ℝ] ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x)) :
    (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x :=
  let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    ContinuousLinearMap.toNormedSpace
  let M_op : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x :=
    -∑ a : Fin (4 * (k + 1)), (Φ (e a)).comp (chiralClifford hD x (e a))
  Polynomial.aeval ((cliffordCasimir hD x).restrictScalars ℝ) (derivationPolyn k) M_op

theorem cliffordDerivationPotential_def (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (Φ : TangentSpace I x →ₗ[ℝ] ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x)) :
    cliffordDerivationPotential hD x e Φ =
      let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
        ContinuousLinearMap.toNormedAddCommGroup
      let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
        ContinuousLinearMap.toNormedSpace
      Polynomial.aeval ((cliffordCasimir hD x).restrictScalars ℝ) (derivationPolyn k)
        (-∑ a : Fin (4 * (k + 1)), (Φ (e a)).comp (chiralClifford hD x (e a))) := by rfl

private theorem trace_eq_zero_of_anti_spinChirality (hD : IsChiralSpinDiracPair o Dpos Dneg)
    (x : M) (T : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x)
    (hodd : (spinChirality hD x).comp T = -(T.comp (spinChirality hD x))) :
    LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) T.toLinearMap = 0 := by
  let _ : FiniteDimensional ℂ (Spos x) := VectorBundle.finiteDimensional ℂ Fpos Spos x
  let _ : FiniteDimensional ℂ (Sneg x) := VectorBundle.finiteDimensional ℂ Fneg Sneg x
  refine trace_eq_zero_of_odd_end x T (fun ψ ↦ ?_) (fun φ ↦ ?_)
  · have h1 := DFunLike.congr_fun hodd (ψ, (0 : Sneg x))
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      spinChirality_apply, neg_zero] at h1
    rcases hp : T (ψ, (0 : Sneg x)) with ⟨a, b⟩
    simp only [hp, spinChirality_apply, Prod.neg_mk, Prod.mk.injEq] at h1
    have h2 : a = -a := h1.1
    have h3 : (2 : ℝ) • a = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h2
    exact smul_eq_zero.mp h3 |>.resolve_left (by norm_num)
  · have h1 := DFunLike.congr_fun hodd ((0 : Spos x), φ)
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      spinChirality_apply] at h1
    have hneg : ((0 : Spos x), -φ) = -((0 : Spos x), φ) := by ext <;> simp
    rw [hneg, map_neg] at h1
    rcases hp : T ((0 : Spos x), φ) with ⟨a, b⟩
    simp only [hp, spinChirality_apply, Prod.neg_mk, neg_neg, Prod.mk.injEq] at h1
    have h2 : -b = b := h1.2
    have h3 : (2 : ℝ) • b = 0 := by
      rw [two_smul]
      exact (eq_neg_iff_add_eq_zero.mp h2.symm)
    exact smul_eq_zero.mp h3 |>.resolve_left (by norm_num)

private theorem spinChirality_comm_of_even_mask (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    {m : ℕ} (e : Fin m → TangentSpace I x) (f : Fin m → Bool)
    (hev : Even (Finset.univ.filter fun a ↦ f a = true).card) :
    (spinChirality hD x).comp (chiralCliffordMask hD x e f) =
      (chiralCliffordMask hD x e f).comp (spinChirality hD x) := by
  obtain ⟨h1, h2⟩ := (chiralCliffordMask_parity hD x e f).1 hev
  refine ContinuousLinearMap.ext fun ⟨ψ, φ⟩ ↦ ?_
  rw [show ((ψ, φ) : (Spos ×ᵇ Sneg) x) = (ψ, 0) + (0, φ) from
    Prod.ext (add_zero ψ).symm (zero_add φ).symm, map_add, map_add]
  simp only [ContinuousLinearMap.comp_apply, spinChirality_apply, neg_zero]
  have hp1 := h1 ψ
  have hp2 := h2 φ
  rcases m1 : chiralCliffordMask hD x e f (ψ, 0) with ⟨a₁, b₁⟩
  rcases m2 : chiralCliffordMask hD x e f (0, φ) with ⟨a₂, b₂⟩
  simp only [m1] at hp1
  simp only [m2] at hp2
  subst hp1; subst hp2
  have hneg : ((0 : Spos x), -φ) = -((0 : Spos x), φ) := by ext <;> simp
  rw [hneg, map_neg, m2]
  simp

private theorem chiralCliffordMask_coord_eq_trace (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (T : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) (g : Fin (4 * (k + 1)) → Bool) :
    (chiralCliffordMaskBasis hD x e.orthonormal).repr T.toLinearMap g =
      (((2 : ℂ) ^ (2 * (k + 1)))⁻¹) *
        LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
          (chiralCliffordMaskInv hD x e.orthonormal g * T).toLinearMap := by
  let b := chiralCliffordMaskBasis hD x e.orthonormal
  change b.repr T.toLinearMap g = _
  have hT : T = ∑ f : Fin (4 * (k + 1)) → Bool,
      b.repr T.toLinearMap f • chiralCliffordMask hD x e f :=
    (chiralCliffordMaskBasis_sum_repr hD x e.orthonormal T).symm
  have hmul : chiralCliffordMaskInv hD x e.orthonormal g * T =
      ∑ f, b.repr T.toLinearMap f •
        (chiralCliffordMaskInv hD x e.orthonormal g * chiralCliffordMask hD x e f) := by
    conv_lhs => rw [hT]
    simp only [Finset.mul_sum, mul_smul_comm]
  have htr := congrArg (fun S : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x ↦
    LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) S.toLinearMap) hmul
  simp only [ContinuousLinearMap.toLinearMap_sum, map_sum, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.map_smul, smul_eq_mul] at htr
  have hsingle : ∀ f : Fin (4 * (k + 1)) → Bool,
      b.repr T.toLinearMap f * LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
        (chiralCliffordMaskInv hD x e.orthonormal g * chiralCliffordMask hD x e f).toLinearMap =
      if f = g then b.repr T.toLinearMap g * (2 : ℂ) ^ (2 * (k + 1)) else 0 := by
    intro f
    by_cases hfg : f = g
    · subst hfg
      simp only [↓reduceIte, chiralCliffordMaskInv_mul_self]
      let _ : FiniteDimensional ℂ ((Spos ×ᵇ Sneg) x) :=
        VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
      change b.repr T.toLinearMap f * LinearMap.trace ℂ _ LinearMap.id = _
      rw [LinearMap.trace_id, finrank_spinTotal_fiber hD x]
      norm_cast
    · simp only [hfg, ↓reduceIte,
        trace_chiralCliffordMaskInv_mul_of_ne hD x e.orthonormal hfg, mul_zero]
  rw [Finset.sum_congr rfl fun f _ ↦ hsingle f] at htr
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htr
  calc b.repr T.toLinearMap g
      = b.repr T.toLinearMap g *
          ((2 : ℂ) ^ (2 * (k + 1)) * ((2 : ℂ) ^ (2 * (k + 1)))⁻¹) := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one]
    _ = ((2 : ℂ) ^ (2 * (k + 1)))⁻¹ *
          (b.repr T.toLinearMap g * (2 : ℂ) ^ (2 * (k + 1))) := by ring
    _ = ((2 : ℂ) ^ (2 * (k + 1)))⁻¹ *
          LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
            (chiralCliffordMaskInv hD x e.orthonormal g * T).toLinearMap := by rw [htr]

private noncomputable def casimirAeval (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (p : Polynomial ℝ) (Z : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :
    (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x :=
  let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    ContinuousLinearMap.toNormedSpace
  Polynomial.aeval ((cliffordCasimir hD x).restrictScalars ℝ) p Z

private lemma casimirAeval_add (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (p q : Polynomial ℝ) (Z : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :
    casimirAeval hD x (p + q) Z = casimirAeval hD x p Z + casimirAeval hD x q Z := by
  let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    ContinuousLinearMap.toNormedSpace
  change Polynomial.aeval ((cliffordCasimir hD x).restrictScalars ℝ) (p + q) Z = _
  simp only [map_add, add_apply]
  rfl

private lemma casimirRestrict_pow_succ (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (m : ℕ) (S : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :
    (((cliffordCasimir hD x).restrictScalars ℝ) ^ (m + 1)) S =
      (((cliffordCasimir hD x).restrictScalars ℝ) ^ m) (cliffordCasimir hD x S) := by
  let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    ContinuousLinearMap.toNormedSpace
  rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  rfl

private lemma casimirPow_comm_spinChirality (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (n : ℕ) (Z : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x)
    (hZ : (spinChirality hD x).comp Z = Z.comp (spinChirality hD x)) :
    (spinChirality hD x).comp
        ((((cliffordCasimir hD x).restrictScalars ℝ) ^ n) Z) =
      ((((cliffordCasimir hD x).restrictScalars ℝ) ^ n) Z).comp (spinChirality hD x) := by
  let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    ContinuousLinearMap.toNormedSpace
  induction n generalizing Z with
  | zero => simpa using hZ
  | succ m ihm =>
    rw [casimirRestrict_pow_succ]
    exact ihm _ (spinChirality_comm_cliffordCasimir hD x _ hZ)

private lemma casimirAeval_props (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (p : Polynomial ℝ) (Z : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :
    ((spinChirality hD x).comp Z = Z.comp (spinChirality hD x) →
      (spinChirality hD x).comp (casimirAeval hD x p Z) =
        (casimirAeval hD x p Z).comp (spinChirality hD x)) ∧
    (LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) Z.toLinearMap = 0 →
      LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) (casimirAeval hD x p Z).toLinearMap = 0) ∧
    (∀ c : ℂ, casimirAeval hD x p (c • Z) = c • casimirAeval hD x p Z) := by
  let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    ContinuousLinearMap.toNormedSpace
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    refine ⟨fun hZ ↦ ?_, fun hZ ↦ ?_, fun c ↦ ?_⟩
    · rw [casimirAeval_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
        ihp.1 hZ, ihq.1 hZ]
    · rw [casimirAeval_add, ContinuousLinearMap.toLinearMap_add, map_add,
        ihp.2.1 hZ, ihq.2.1 hZ, add_zero]
    · rw [casimirAeval_add, casimirAeval_add, ihp.2.2 c, ihq.2.2 c, smul_add]
  | monomial n a =>
    have hpow : ∀ S : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x,
        (LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) S.toLinearMap = 0 →
          LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
            ((((cliffordCasimir hD x).restrictScalars ℝ) ^ n) S).toLinearMap = 0) ∧
        (∀ c : ℂ, (((cliffordCasimir hD x).restrictScalars ℝ) ^ n) (c • S) =
          c • (((cliffordCasimir hD x).restrictScalars ℝ) ^ n) S) := by
      intro S
      induction n generalizing S with
      | zero => simp
      | succ m ihm =>
        refine ⟨fun hS ↦ ?_, fun c ↦ ?_⟩
        · rw [casimirRestrict_pow_succ]
          refine (ihm _).1 ?_
          rw [trace_cliffordCasimir, hS, mul_zero]
        · rw [casimirRestrict_pow_succ, (cliffordCasimir hD x).map_smul,
            (ihm (cliffordCasimir hD x S)).2 c, ← casimirRestrict_pow_succ]
    have hmon : ∀ S : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x,
        casimirAeval hD x (Polynomial.monomial n a) S =
          a • ((((cliffordCasimir hD x).restrictScalars ℝ) ^ n) S) := by
      intro S
      change Polynomial.aeval ((cliffordCasimir hD x).restrictScalars ℝ)
        (Polynomial.monomial n a) S = _
      rw [Polynomial.aeval_monomial, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
        one_apply_eq_self]
    refine ⟨fun hZ ↦ ?_, fun hZ ↦ ?_, fun c ↦ ?_⟩
    · rw [hmon, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
        casimirPow_comm_spinChirality hD x n Z hZ]
    · rw [hmon, ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul_of_tower,
        (hpow Z).1 hZ, smul_zero]
    · rw [hmon, hmon, (hpow Z).2 c, smul_comm a c]

private lemma odd_anti_self_trace_sum_zero (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (Φ : TangentSpace I x →ₗ[ℝ] ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x))
    (hanti : ∀ u, Φ u * chiralClifford hD x u + chiralClifford hD x u * Φ u = 0) :
    LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
      (∑ a : Fin (4 * (k + 1)), (Φ (e a)).comp (chiralClifford hD x (e a))).toLinearMap = 0 := by
  rw [ContinuousLinearMap.toLinearMap_sum, map_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have ha := hanti (e a)
  have htr : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
        (Φ (e a) * chiralClifford hD x (e a)).toLinearMap =
      -LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
        (Φ (e a) * chiralClifford hD x (e a)).toLinearMap := by
    have hsum := congrArg (fun S : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x ↦
      LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) S.toLinearMap) ha
    rw [ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_zero,
      map_zero] at hsum
    have hcomm : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
          (chiralClifford hD x (e a) * Φ (e a)).toLinearMap =
        LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
          (Φ (e a) * chiralClifford hD x (e a)).toLinearMap := by
      change LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
          ((chiralClifford hD x (e a)).toLinearMap * (Φ (e a)).toLinearMap) =
        LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
          ((Φ (e a)).toLinearMap * (chiralClifford hD x (e a)).toLinearMap)
      rw [LinearMap.trace_mul_comm]
    rw [hcomm] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have h2 : (2 : ℂ) * LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
      (Φ (e a) * chiralClifford hD x (e a)).toLinearMap = 0 := by
    rw [two_mul, eq_neg_iff_add_eq_zero.mp htr]
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma contraction_coord_zero_of_even (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (T : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x)
    (hodd : (spinChirality hD x).comp T = -(T.comp (spinChirality hD x)))
    (f : Fin (4 * (k + 1)) → Bool)
    (hev : Even (Finset.univ.filter fun i ↦ f i = true).card) :
    (chiralCliffordMaskBasis hD x e.orthonormal).repr T.toLinearMap f = 0 := by
  rw [chiralCliffordMask_coord_eq_trace]
  have hcomm_inv : (spinChirality hD x).comp (chiralCliffordMaskInv hD x e.orthonormal f) =
      (chiralCliffordMaskInv hD x e.orthonormal f).comp (spinChirality hD x) :=
    chiralCliffordMaskInv_comm_of_comm hD x e.orthonormal f
      (spinChirality_comm_of_even_mask hD x e f hev)
  have hodd_prod : (spinChirality hD x).comp
        (chiralCliffordMaskInv hD x e.orthonormal f * T) =
      -((chiralCliffordMaskInv hD x e.orthonormal f * T).comp (spinChirality hD x)) := by
    change (spinChirality hD x).comp
        ((chiralCliffordMaskInv hD x e.orthonormal f).comp T) = _
    rw [← ContinuousLinearMap.comp_assoc, hcomm_inv, ContinuousLinearMap.comp_assoc,
      hodd, ContinuousLinearMap.comp_neg]
    rfl
  rw [trace_eq_zero_of_anti_spinChirality hD x _ hodd_prod, mul_zero]

private lemma contraction_coord_zero_of_odd_mem (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (Ψ : TangentSpace I x →ₗ[ℝ] ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x))
    (hanti : ∀ u, Ψ u * chiralClifford hD x u + chiralClifford hD x u * Ψ u = 0)
    (a : Fin (4 * (k + 1))) (f : Fin (4 * (k + 1)) → Bool)
    (hev : ¬ Even (Finset.univ.filter fun i ↦ f i = true).card) (hfa : f a = true) :
    (chiralCliffordMaskBasis hD x e.orthonormal).repr (Ψ (e a)).toLinearMap f = 0 := by
  have hcomm_a : chiralClifford hD x (e a) * chiralCliffordMask hD x e f =
      chiralCliffordMask hD x e f * chiralClifford hD x (e a) := by
    have h1 := chiralClifford_comm_chiralCliffordMask hD x e.orthonormal f a
    obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hev
    have hcard_pos : 0 < (Finset.univ.filter fun i ↦ f i = true).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa⟩⟩
    have hpow : (-1 : ℝ) ^ ((Finset.univ.filter fun i ↦ f i = true).card - 1) = 1 := by
      rw [show (Finset.univ.filter fun i ↦ f i = true).card - 1 = 2 * r by omega, pow_mul]
      norm_num
    simpa [hfa, hpow] using h1
  have hsq_a : chiralClifford hD x (e a) * chiralClifford hD x (e a) =
      -ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) :=
    chiralClifford_comp_self_of_norm_one hD x (e.orthonormal.1 a)
  have hanti_tr : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
      ((chiralCliffordMaskInv hD x e.orthonormal f *
        (Ψ (e a) * chiralClifford hD x (e a) + chiralClifford hD x (e a) * Ψ (e a))) *
        chiralClifford hD x (e a)).toLinearMap = 0 := by
    rw [hanti (e a), mul_zero, zero_mul, ContinuousLinearMap.toLinearMap_zero, map_zero]
  have hleft : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
      ((chiralCliffordMaskInv hD x e.orthonormal f *
        (Ψ (e a) * chiralClifford hD x (e a))) *
        chiralClifford hD x (e a)).toLinearMap =
      -LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
        (chiralCliffordMaskInv hD x e.orthonormal f * Ψ (e a)).toLinearMap := by
    rw [mul_assoc (chiralCliffordMaskInv hD x e.orthonormal f), mul_assoc (Ψ (e a)), hsq_a,
      mul_neg, mul_id_clm, mul_neg, ContinuousLinearMap.toLinearMap_neg, map_neg]
  have hright : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
      ((chiralCliffordMaskInv hD x e.orthonormal f *
        (chiralClifford hD x (e a) * Ψ (e a))) *
        chiralClifford hD x (e a)).toLinearMap =
      -LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
        (chiralCliffordMaskInv hD x e.orthonormal f * Ψ (e a)).toLinearMap := by
    have hinv_comm :
        chiralCliffordMaskInv hD x e.orthonormal f * chiralClifford hD x (e a) =
          chiralClifford hD x (e a) * chiralCliffordMaskInv hD x e.orthonormal f :=
      (chiralCliffordMaskInv_comm_of_comm hD x e.orthonormal f hcomm_a).symm
    change LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
      ((chiralCliffordMaskInv hD x e.orthonormal f * chiralClifford hD x (e a) *
          Ψ (e a)).toLinearMap *
        (chiralClifford hD x (e a)).toLinearMap) = _
    rw [LinearMap.trace_mul_comm, ← ContinuousLinearMap.toLinearMap_mul, hinv_comm,
      mul_assoc (chiralClifford hD x (e a)),
      ← mul_assoc (chiralClifford hD x (e a)) (chiralClifford hD x (e a)),
      hsq_a, neg_mul, id_mul_clm, ContinuousLinearMap.toLinearMap_neg, map_neg]
  rw [mul_add, add_mul, ContinuousLinearMap.toLinearMap_add, map_add, hleft, hright] at hanti_tr
  have h2 : (2 : ℂ) * LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
      (chiralCliffordMaskInv hD x e.orthonormal f * Ψ (e a)).toLinearMap = 0 := by
    calc (2 : ℂ) * _
        = -(-LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
            (chiralCliffordMaskInv hD x e.orthonormal f * Ψ (e a)).toLinearMap +
            -LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
            (chiralCliffordMaskInv hD x e.orthonormal f * Ψ (e a)).toLinearMap) := by ring
      _ = -0 := congrArg Neg.neg hanti_tr
      _ = 0 := neg_zero
  rw [chiralCliffordMask_coord_eq_trace, (mul_eq_zero.mp h2).resolve_left (by norm_num), mul_zero]

private lemma contraction_eval_pair (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (Ψ : TangentSpace I x →ₗ[ℝ] ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x))
    (hodd : ∀ u, (spinChirality hD x).comp (Ψ u) = -((Ψ u).comp (spinChirality hD x)))
    (m : Fin (4 * (k + 1)) → Bool) (x₁ x₂ : Fin (4 * (k + 1)))
    (hne : x₁ ≠ x₂) (hm2 : m x₂ = true) :
    LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
      (chiralCliffordMaskInv hD x e.orthonormal m *
        ((Ψ (e x₁) * chiralClifford hD x (e x₂) +
            chiralClifford hD x (e x₂) * Ψ (e x₁)) *
          chiralClifford hD x (e x₁) * chiralClifford hD x (e x₂))).toLinearMap =
    2 * LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
      (chiralCliffordMaskInv hD x e.orthonormal m *
        (Ψ (e x₁) * chiralClifford hD x (e x₁))).toLinearMap := by
  let b := chiralCliffordMaskBasis hD x e.orthonormal
  have hcomm_12 : chiralClifford hD x (e x₂) * chiralClifford hD x (e x₁) =
      -(chiralClifford hD x (e x₁) * chiralClifford hD x (e x₂)) :=
    chiralClifford_anticomm_of_ortho hD x (e.orthonormal.2 (Ne.symm hne))
  have hsq_2 : chiralClifford hD x (e x₂) * chiralClifford hD x (e x₂) =
      -ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) :=
    chiralClifford_comp_self_of_norm_one hD x (e.orthonormal.1 x₂)
  have hexp : Ψ (e x₁) = ∑ g : Fin (4 * (k + 1)) → Bool,
      b.repr (Ψ (e x₁)).toLinearMap g • chiralCliffordMask hD x e g :=
    (chiralCliffordMaskBasis_sum_repr hD x e.orthonormal (Ψ (e x₁))).symm
  have hsplit_sum :
      Ψ (e x₁) * chiralClifford hD x (e x₂) + chiralClifford hD x (e x₂) * Ψ (e x₁) =
      ∑ g : Fin (4 * (k + 1)) → Bool,
        b.repr (Ψ (e x₁)).toLinearMap g •
          (chiralCliffordMask hD x e g * chiralClifford hD x (e x₂) +
            chiralClifford hD x (e x₂) * chiralCliffordMask hD x e g) := by
    conv_lhs => rw [hexp]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_add_distrib, ← smul_add]
  have hu_exp : (2 : ℂ) * LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
      (chiralCliffordMaskInv hD x e.orthonormal m *
        (Ψ (e x₁) * chiralClifford hD x (e x₁))).toLinearMap =
      ∑ g : Fin (4 * (k + 1)) → Bool,
        b.repr (Ψ (e x₁)).toLinearMap g *
          (2 * LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
            (chiralCliffordMaskInv hD x e.orthonormal m *
              (chiralCliffordMask hD x e g * chiralClifford hD x (e x₁))).toLinearMap) := by
    conv_lhs => rw [hexp]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ContinuousLinearMap.toLinearMap_sum, map_sum,
      ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    ring
  rw [hsplit_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
    ContinuousLinearMap.toLinearMap_sum, map_sum, hu_exp]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.map_smul, smul_eq_mul]
  by_cases hgev : Even (Finset.univ.filter fun i ↦ g i = true).card
  · rw [contraction_coord_zero_of_even hD x e (Ψ (e x₁)) (hodd (e x₁)) g hgev,
      zero_mul, zero_mul]
  · by_cases hgx2 : g x₂ = true
    · have hcomm_2 : chiralClifford hD x (e x₂) * chiralCliffordMask hD x e g =
          chiralCliffordMask hD x e g * chiralClifford hD x (e x₂) := by
        have h1 := chiralClifford_comm_chiralCliffordMask hD x e.orthonormal g x₂
        have hcard_pos : 0 < (Finset.univ.filter fun i ↦ g i = true).card :=
          Finset.card_pos.mpr ⟨x₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgx2⟩⟩
        obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hgev
        have hpow : (-1 : ℝ) ^ ((Finset.univ.filter fun i ↦ g i = true).card - 1) = 1 := by
          rw [show (Finset.univ.filter fun i ↦ g i = true).card - 1 = 2 * r by omega, pow_mul]
          norm_num
        simpa [hgx2, hpow] using h1
      have hcalc : (chiralCliffordMask hD x e g * chiralClifford hD x (e x₂) +
            chiralClifford hD x (e x₂) * chiralCliffordMask hD x e g) *
            chiralClifford hD x (e x₁) * chiralClifford hD x (e x₂) =
          (2 : ℂ) • (chiralCliffordMask hD x e g * chiralClifford hD x (e x₁)) := by
        rw [hcomm_2, ← two_smul ℂ, smul_mul_assoc, smul_mul_assoc,
          mul_assoc (chiralCliffordMask hD x e g), mul_assoc (chiralCliffordMask hD x e g),
          hcomm_12, neg_mul, mul_neg, mul_assoc (chiralClifford hD x (e x₁)),
          hsq_2, mul_neg, mul_id_clm, mul_neg, neg_neg]
      rw [hcalc, mul_smul_comm, ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul,
        smul_eq_mul]
    · have hgx2' : g x₂ = false := Bool.eq_false_iff.2 hgx2
      have hcomm_2 : chiralClifford hD x (e x₂) * chiralCliffordMask hD x e g =
          -(chiralCliffordMask hD x e g * chiralClifford hD x (e x₂)) := by
        have h1 := chiralClifford_comm_chiralCliffordMask hD x e.orthonormal g x₂
        obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hgev
        have hpow : (-1 : ℝ) ^ (Finset.univ.filter fun i ↦ g i = true).card = -1 := by
          rw [hr, pow_add, pow_mul]; norm_num
        simpa [hgx2', hpow] using h1
      have hzero_left : chiralCliffordMask hD x e g * chiralClifford hD x (e x₂) +
          chiralClifford hD x (e x₂) * chiralCliffordMask hD x e g = 0 := by
        rw [hcomm_2, add_neg_cancel]
      rw [hzero_left, zero_mul, zero_mul, mul_zero, ContinuousLinearMap.toLinearMap_zero,
        map_zero, mul_zero]
      have hne_flip : flipBit x₁ g ≠ m := by
        intro hEq
        have h2 := congrFun hEq x₂
        simp [hm2, hgx2', flipBit_of_ne g (Ne.symm hne)] at h2
      rw [chiralCliffordMask_comp_chiralClifford hD x e.orthonormal g x₁, mul_smul_comm,
        ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul_of_tower,
        trace_chiralCliffordMaskInv_mul_of_ne hD x e.orthonormal hne_flip, smul_zero,
        mul_zero, mul_zero]

private lemma clifford_contraction_injective (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (Ψ : TangentSpace I x →ₗ[ℝ] ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x))
    (hodd : ∀ u, (spinChirality hD x).comp (Ψ u) = -((Ψ u).comp (spinChirality hD x)))
    (hanti : ∀ u, Ψ u * chiralClifford hD x u + chiralClifford hD x u * Ψ u = 0)
    (hzero : ∑ a : Fin (4 * (k + 1)), (Ψ (e a)).comp (chiralClifford hD x (e a)) = 0) :
    Ψ = 0 := by
  let b := chiralCliffordMaskBasis hD x e.orthonormal
  have hpolar : ∀ a c : Fin (4 * (k + 1)),
      Ψ (e a) * chiralClifford hD x (e c) + chiralClifford hD x (e c) * Ψ (e a) +
        (Ψ (e c) * chiralClifford hD x (e a) + chiralClifford hD x (e a) * Ψ (e c)) = 0 := by
    intro a c
    have hsplit : Ψ (e a) * chiralClifford hD x (e c) + chiralClifford hD x (e c) * Ψ (e a) +
          (Ψ (e c) * chiralClifford hD x (e a) + chiralClifford hD x (e a) * Ψ (e c)) +
          (Ψ (e a) * chiralClifford hD x (e a) + chiralClifford hD x (e a) * Ψ (e a)) +
          (Ψ (e c) * chiralClifford hD x (e c) + chiralClifford hD x (e c) * Ψ (e c)) = 0 := by
      have hid : Ψ (e a) * chiralClifford hD x (e c) + chiralClifford hD x (e c) * Ψ (e a) +
            (Ψ (e c) * chiralClifford hD x (e a) + chiralClifford hD x (e a) * Ψ (e c)) +
            (Ψ (e a) * chiralClifford hD x (e a) + chiralClifford hD x (e a) * Ψ (e a)) +
            (Ψ (e c) * chiralClifford hD x (e c) + chiralClifford hD x (e c) * Ψ (e c)) =
          (Ψ (e a) + Ψ (e c)) * (chiralClifford hD x (e a) + chiralClifford hD x (e c)) +
            (chiralClifford hD x (e a) + chiralClifford hD x (e c)) *
              (Ψ (e a) + Ψ (e c)) := by
        simp only [add_mul, mul_add]; abel
      rw [hid, ← Ψ.map_add, ← (chiralClifford hD x).map_add]
      exact hanti (e a + e c)
    rw [hanti (e a), hanti (e c), add_zero, add_zero] at hsplit
    exact hsplit
  have hcoord : ∀ a : Fin (4 * (k + 1)), ∀ f : Fin (4 * (k + 1)) → Bool,
      b.repr (Ψ (e a)).toLinearMap f = 0 := by
    intro a f
    by_cases hev : Even (Finset.univ.filter fun i ↦ f i = true).card
    · exact contraction_coord_zero_of_even hD x e (Ψ (e a)) (hodd (e a)) f hev
    · by_cases hfa : f a = true
      · exact contraction_coord_zero_of_odd_mem hD x e Ψ hanti a f hev hfa
      · have hfa' : f a = false := Bool.eq_false_iff.2 hfa
        let m : Fin (4 * (k + 1)) → Bool := flipBit a f
        let u (c : Fin (4 * (k + 1))) : ℂ :=
          LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
            (chiralCliffordMaskInv hD x e.orthonormal m *
              (Ψ (e c) * chiralClifford hD x (e c))).toLinearMap
        have hm_a : m a = true := by simp [m, hfa']
        have hu_zero : ∀ c : Fin (4 * (k + 1)), m c = false → u c = 0 := by
          intro c hmc
          have hexp : Ψ (e c) = ∑ g : Fin (4 * (k + 1)) → Bool,
              b.repr (Ψ (e c)).toLinearMap g • chiralCliffordMask hD x e g :=
            (chiralCliffordMaskBasis_sum_repr hD x e.orthonormal (Ψ (e c))).symm
          have htr : u c = ∑ g : Fin (4 * (k + 1)) → Bool,
              b.repr (Ψ (e c)).toLinearMap g *
                LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
                  (chiralCliffordMaskInv hD x e.orthonormal m *
                    (chiralCliffordMask hD x e g * chiralClifford hD x (e c))).toLinearMap := by
            change LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
              (chiralCliffordMaskInv hD x e.orthonormal m *
                (Ψ (e c) * chiralClifford hD x (e c))).toLinearMap = _
            conv_lhs => rw [hexp]
            simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
              ContinuousLinearMap.toLinearMap_sum, map_sum,
              ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul, smul_eq_mul]
          rw [htr]
          refine Finset.sum_eq_zero fun g _ ↦ ?_
          by_cases hgc : g c = true
          · by_cases hgev : Even (Finset.univ.filter fun i ↦ g i = true).card
            · rw [contraction_coord_zero_of_even hD x e (Ψ (e c)) (hodd (e c)) g hgev, zero_mul]
            · rw [contraction_coord_zero_of_odd_mem hD x e Ψ hanti c g hgev hgc, zero_mul]
          · have hflip_ne : flipBit c g ≠ m := by
              intro hEq
              have hc := congrFun hEq c
              have hgc' : g c = false := Bool.eq_false_iff.2 hgc
              simp [hmc, hgc'] at hc
            rw [chiralCliffordMask_comp_chiralClifford hD x e.orthonormal g c,
              mul_smul_comm, ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul_of_tower,
              trace_chiralCliffordMaskInv_mul_of_ne hD x e.orthonormal hflip_ne, smul_zero,
              mul_zero]
        have hu_eq : ∀ c d : Fin (4 * (k + 1)), m c = true → m d = true → u c = u d := by
          intro c d hmc hmd
          by_cases hcd : c = d
          · subst hcd; rfl
          · have hp_cd := congrArg (fun S : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x ↦
              LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
                (chiralCliffordMaskInv hD x e.orthonormal m *
                  (S * chiralClifford hD x (e c) * chiralClifford hD x (e d))).toLinearMap)
              (hpolar c d)
            rw [zero_mul, zero_mul, mul_zero, ContinuousLinearMap.toLinearMap_zero, map_zero]
              at hp_cd
            have hp_cd_1 := contraction_eval_pair hD x e Ψ hodd m c d hcd hmd
            have hp_cd_2 : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
                (chiralCliffordMaskInv hD x e.orthonormal m *
                  ((Ψ (e d) * chiralClifford hD x (e c) +
                      chiralClifford hD x (e c) * Ψ (e d)) *
                    chiralClifford hD x (e c) * chiralClifford hD x (e d))).toLinearMap =
                -(2 * u d) := by
              have hswap : chiralClifford hD x (e c) * chiralClifford hD x (e d) =
                  -(chiralClifford hD x (e d) * chiralClifford hD x (e c)) :=
                chiralClifford_anticomm_of_ortho hD x (e.orthonormal.2 hcd)
              have hneg : (Ψ (e d) * chiralClifford hD x (e c) +
                    chiralClifford hD x (e c) * Ψ (e d)) *
                    chiralClifford hD x (e c) * chiralClifford hD x (e d) =
                  -((Ψ (e d) * chiralClifford hD x (e c) +
                      chiralClifford hD x (e c) * Ψ (e d)) *
                    chiralClifford hD x (e d) * chiralClifford hD x (e c)) := by
                rw [mul_assoc _ (chiralClifford hD x (e c)), hswap, mul_neg, mul_assoc]
              rw [hneg, mul_neg, ContinuousLinearMap.toLinearMap_neg, map_neg,
                contraction_eval_pair hD x e Ψ hodd m d c (Ne.symm hcd) hmc]
            rw [add_mul, add_mul, mul_add, ContinuousLinearMap.toLinearMap_add, map_add,
              hp_cd_1, hp_cd_2] at hp_cd
            have h2 : (2 : ℂ) * (u c - u d) = 0 := by
              calc (2 : ℂ) * (u c - u d) = 2 * u c + -(2 * u d) := by ring
                _ = 0 := hp_cd
            exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))
        have hu_sum : ∑ c : Fin (4 * (k + 1)), u c = 0 := by
          have hz := congrArg (fun S : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x ↦
            LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
              (chiralCliffordMaskInv hD x e.orthonormal m * S).toLinearMap) hzero
          rw [mul_zero, ContinuousLinearMap.toLinearMap_zero, map_zero, Finset.mul_sum,
            ContinuousLinearMap.toLinearMap_sum, map_sum] at hz
          exact hz
        have hua_zero : u a = 0 := by
          have hconst : ∑ c : Fin (4 * (k + 1)), u c =
              ((Finset.univ.filter fun c ↦ m c = true).card : ℂ) * u a := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c ↦ m c = true)]
            have h2 : ∑ c ∈ Finset.univ.filter (fun c ↦ ¬ m c = true), u c = 0 :=
              Finset.sum_eq_zero fun c hc ↦ hu_zero c
                (Bool.eq_false_iff.2 (Finset.mem_filter.mp hc).2)
            have h1 : ∑ c ∈ Finset.univ.filter (fun c ↦ m c = true), u c =
                ((Finset.univ.filter fun c ↦ m c = true).card : ℂ) * u a := by
              rw [Finset.sum_congr rfl fun c hc ↦ hu_eq c a (Finset.mem_filter.mp hc).2 hm_a,
                Finset.sum_const, nsmul_eq_mul]
            rw [h1, h2, add_zero]
          rw [hconst] at hu_sum
          have hpos : (Finset.univ.filter fun c ↦ m c = true).card ≠ 0 :=
            (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_a⟩⟩).ne'
          exact (mul_eq_zero.mp hu_sum).resolve_left (by exact_mod_cast hpos)
        have hexp : Ψ (e a) = ∑ g : Fin (4 * (k + 1)) → Bool,
            b.repr (Ψ (e a)).toLinearMap g • chiralCliffordMask hD x e g :=
          (chiralCliffordMaskBasis_sum_repr hD x e.orthonormal (Ψ (e a))).symm
        have hua_single : u a =
            b.repr (Ψ (e a)).toLinearMap f *
              (((if f a then (-1 : ℝ) else 1) *
                (-1 : ℝ) ^ ((Finset.univ.filter fun i ↦ a < i ∧ f i = true).card)) •
                ((2 : ℂ) ^ (2 * (k + 1)))) := by
          change LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
            (chiralCliffordMaskInv hD x e.orthonormal m *
              (Ψ (e a) * chiralClifford hD x (e a))).toLinearMap = _
          conv_lhs => rw [hexp]
          simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
            ContinuousLinearMap.toLinearMap_sum, map_sum, ContinuousLinearMap.toLinearMap_smul,
            LinearMap.map_smul, smul_eq_mul]
          rw [Finset.sum_eq_single f]
          · have htr_id : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
                (ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x)).toLinearMap =
                (2 : ℂ) ^ (2 * (k + 1)) := by
              let _ : FiniteDimensional ℂ ((Spos ×ᵇ Sneg) x) :=
                VectorBundle.finiteDimensional ℂ (Fpos × Fneg) (Spos ×ᵇ Sneg) x
              change LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) LinearMap.id = _
              rw [LinearMap.trace_id, finrank_spinTotal_fiber hD x]
              norm_cast
            conv_lhs =>
              rw [chiralCliffordMask_comp_chiralClifford hD x e.orthonormal f a,
                mul_smul_comm, ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul_of_tower,
                show flipBit a f = m from rfl, chiralCliffordMaskInv_mul_self, htr_id]
            rw [mul_smul_comm]
          · intro g _ hgf
            rw [chiralCliffordMask_comp_chiralClifford hD x e.orthonormal g a, mul_smul_comm,
              ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul_of_tower]
            have hne_m : flipBit a g ≠ m := fun hEq ↦ hgf (by
              have h1 := congrArg (flipBit a) hEq
              simpa [m, flipBit_flipBit] using h1)
            rw [trace_chiralCliffordMaskInv_mul_of_ne hD x e.orthonormal hne_m, smul_zero,
              mul_zero]
          · intro hf_abs
            exact absurd (Finset.mem_univ f) hf_abs
        rw [hua_single] at hua_zero
        have hnz : (((if f a then (-1 : ℝ) else 1) *
            (-1 : ℝ) ^ ((Finset.univ.filter fun i ↦ a < i ∧ f i = true).card)) •
            ((2 : ℂ) ^ (2 * (k + 1)))) ≠ 0 := by
          rw [Complex.real_smul]
          refine mul_ne_zero ?_ (pow_ne_zero _ (by norm_num))
          norm_cast
          refine mul_ne_zero ?_ (pow_ne_zero _ (by norm_num))
          by_cases hfa' : f a = true <;> simp [hfa']
        exact (mul_eq_zero.mp hua_zero).resolve_right hnz
  have hΨ_e : ∀ a : Fin (4 * (k + 1)), Ψ (e a) = 0 := fun a ↦ by
    have hsum : ∑ f : Fin (4 * (k + 1)) → Bool,
        b.repr (Ψ (e a)).toLinearMap f • chiralCliffordMask hD x e f = Ψ (e a) :=
      chiralCliffordMaskBasis_sum_repr hD x e.orthonormal (Ψ (e a))
    simp only [hcoord a, zero_smul, Finset.sum_const_zero] at hsum
    exact hsum.symm
  refine LinearMap.ext fun v ↦ ?_
  have hΨv : Ψ v = 0 := by
    rw [← e.sum_repr v, map_sum]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [map_smul, hΨ_e a, smul_zero]
  rw [hΨv]
  rfl

private lemma odd_mask_coord_of_even_end (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (T : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x)
    (hTev : (spinChirality hD x).comp T = T.comp (spinChirality hD x))
    (f : Fin (4 * (k + 1)) → Bool)
    (hfodd : ¬ Even (Finset.univ.filter fun a ↦ f a = true).card) :
    (chiralCliffordMaskBasis hD x e.orthonormal).repr T.toLinearMap f = 0 := by
  rw [chiralCliffordMask_coord_eq_trace]
  obtain ⟨h1, h2⟩ := (chiralCliffordMask_parity hD x e f).2 hfodd
  let _ : FiniteDimensional ℂ (Spos x) := VectorBundle.finiteDimensional ℂ Fpos Spos x
  let _ : FiniteDimensional ℂ (Sneg x) := VectorBundle.finiteDimensional ℂ Fneg Sneg x
  have hTev_pos : ∀ ψ : Spos x, (T (ψ, 0)).2 = 0 := fun ψ ↦ by
    have h := DFunLike.congr_fun hTev (ψ, (0 : Sneg x))
    simp only [ContinuousLinearMap.comp_apply, spinChirality_apply, neg_zero] at h
    rcases hp : T (ψ, (0 : Sneg x)) with ⟨a, b⟩
    simp only [hp, spinChirality_apply, Prod.mk.injEq] at h
    have hb : b = -b := h.2.symm
    have h2b : (2 : ℝ) • b = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hb
    exact smul_eq_zero.mp h2b |>.resolve_left (by norm_num)
  have hTev_neg : ∀ φ : Sneg x, (T (0, φ)).1 = 0 := fun φ ↦ by
    have h := DFunLike.congr_fun hTev ((0 : Spos x), φ)
    simp only [ContinuousLinearMap.comp_apply, spinChirality_apply] at h
    have hneg : ((0 : Spos x), -φ) = -((0 : Spos x), φ) := by ext <;> simp
    rw [hneg, map_neg] at h
    rcases hp : T ((0 : Spos x), φ) with ⟨a, b⟩
    simp only [hp, spinChirality_apply, Prod.neg_mk, Prod.mk.injEq] at h
    have ha : a = -a := h.1
    have h2a : (2 : ℝ) • a = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp ha
    exact smul_eq_zero.mp h2a |>.resolve_left (by norm_num)
  have hodd_prod : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x)
      (chiralCliffordMaskInv hD x e.orthonormal f * T).toLinearMap = 0 := by
    refine trace_eq_zero_of_odd_end x _ (fun ψ ↦ ?_) (fun φ ↦ ?_)
    · change (chiralCliffordMaskInv hD x e.orthonormal f (T (ψ, 0))).1 = 0
      rcases hp : T (ψ, (0 : Sneg x)) with ⟨a, b⟩
      have hb : b = 0 := by simpa [hp] using hTev_pos ψ
      subst hb
      exact chiralCliffordMaskInv_fst_eq_zero hD x e.orthonormal f (h1 a)
    · change (chiralCliffordMaskInv hD x e.orthonormal f (T (0, φ))).2 = 0
      rcases hp : T ((0 : Spos x), φ) with ⟨a, b⟩
      have ha : a = 0 := by simpa [hp] using hTev_neg φ
      subst ha
      exact chiralCliffordMaskInv_snd_eq_zero hD x e.orthonormal f (h2 b)
  rw [hodd_prod, mul_zero]

/-- **Inner derivation solver on `End_ℂ((Spos ×ᵇ Sneg) x)`**: if `Φ : T_x M → End_ℂ(S_x)`
is odd (`spinChirality * Φ u = - Φ u * spinChirality`) and satisfies
`Φ u * c u + c u * Φ u = 0`, then `B := cliffordDerivationPotential hD x e Φ` is even, traceless,
and satisfies `B * c v - c v * B = Φ v` for all `v : T_x M`. -/
theorem clifford_inner_derivation (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (Φ : TangentSpace I x →ₗ[ℝ] ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x))
    (hodd : ∀ u, (spinChirality hD x).comp (Φ u) = -((Φ u).comp (spinChirality hD x)))
    (hanti : ∀ u, Φ u * chiralClifford hD x u + chiralClifford hD x u * Φ u = 0) :
    let B := cliffordDerivationPotential hD x e Φ
    (spinChirality hD x).comp B = B.comp (spinChirality hD x) ∧
      LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) B.toLinearMap = 0 ∧
      ∀ v : TangentSpace I x, B * chiralClifford hD x v - chiralClifford hD x v * B = Φ v := by
  let M_op : (Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x :=
    -∑ a : Fin (4 * (k + 1)), (Φ (e a)).comp (chiralClifford hD x (e a))
  let B := cliffordDerivationPotential hD x e Φ
  have hB_def : B = casimirAeval hD x (derivationPolyn k) M_op := rfl
  have hM_even : (spinChirality hD x).comp M_op = M_op.comp (spinChirality hD x) := by
    refine ContinuousLinearMap.ext fun s ↦ ?_
    simp only [M_op, ContinuousLinearMap.comp_apply, neg_apply, sum_apply, map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have ha : (spinChirality hD x).comp ((Φ (e a)).comp (chiralClifford hD x (e a))) =
        ((Φ (e a)).comp (chiralClifford hD x (e a))).comp (spinChirality hD x) := by
      rw [← ContinuousLinearMap.comp_assoc, hodd (e a), ContinuousLinearMap.neg_comp,
        ContinuousLinearMap.comp_assoc, spinChirality_comp_chiralClifford hD x (e a),
        ContinuousLinearMap.comp_neg, neg_neg, ContinuousLinearMap.comp_assoc]
    exact DFunLike.congr_fun ha s
  have hB_even : (spinChirality hD x).comp B = B.comp (spinChirality hD x) :=
    (casimirAeval_props hD x (derivationPolyn k) M_op).1 hM_even
  have hM_tr : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) M_op.toLinearMap = 0 := by
    simp only [M_op, ContinuousLinearMap.toLinearMap_neg, map_neg, neg_eq_zero]
    exact odd_anti_self_trace_sum_zero hD x e Φ hanti
  have hB_tr : LinearMap.trace ℂ ((Spos ×ᵇ Sneg) x) B.toLinearMap = 0 :=
    (casimirAeval_props hD x (derivationPolyn k) M_op).2.1 hM_tr
  refine ⟨hB_even, hB_tr, fun v ↦ ?_⟩
  let b := chiralCliffordMaskBasis hD x e.orthonormal
  have hM_exp : M_op = ∑ f : Fin (4 * (k + 1)) → Bool,
      b.repr M_op.toLinearMap f • chiralCliffordMask hD x e f :=
    (chiralCliffordMaskBasis_sum_repr hD x e.orthonormal M_op).symm
  have hM_false : b.repr M_op.toLinearMap (fun _ ↦ false) = 0 := by
    dsimp only [b]
    rw [chiralCliffordMask_coord_eq_trace, chiralCliffordMaskInv_false, id_mul_clm, hM_tr,
      mul_zero]
  have hB_contr : -∑ a : Fin (4 * (k + 1)),
      (B * chiralClifford hD x (e a) - chiralClifford hD x (e a) * B) *
        chiralClifford hD x (e a) = M_op := by
    let P := casimirAeval hD x (derivationPolyn k)
    have hB_exp : B = ∑ f : Fin (4 * (k + 1)) → Bool,
        b.repr M_op.toLinearMap f • P (chiralCliffordMask hD x e f) := by
      change casimirAeval hD x (derivationPolyn k) M_op = _
      conv_lhs => rw [hM_exp]
      let _ : NormedAddCommGroup ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
        ContinuousLinearMap.toNormedAddCommGroup
      let _ : NormedSpace ℂ ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
        ContinuousLinearMap.toNormedSpace
      change Polynomial.aeval ((cliffordCasimir hD x).restrictScalars ℝ) (derivationPolyn k) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      exact (casimirAeval_props hD x (derivationPolyn k) (chiralCliffordMask hD x e f)).2.2
        (b.repr M_op.toLinearMap f)
    have hterm : ∀ f : Fin (4 * (k + 1)) → Bool,
        b.repr M_op.toLinearMap f •
          (-∑ a : Fin (4 * (k + 1)),
            (P (chiralCliffordMask hD x e f) * chiralClifford hD x (e a) -
              chiralClifford hD x (e a) * P (chiralCliffordMask hD x e f)) *
              chiralClifford hD x (e a)) =
          b.repr M_op.toLinearMap f • chiralCliffordMask hD x e f := by
      intro f
      by_cases hf0 : f = fun _ ↦ false
      · subst hf0
        rw [hM_false, zero_smul, zero_smul]
      · by_cases hev : Even (Finset.univ.filter fun a ↦ f a = true).card
        · set N : ℕ := (Finset.univ.filter fun a ↦ f a = true).card
          have hN_pos : 0 < N := by
            obtain ⟨a, ha⟩ : ∃ a, f a = true := by
              by_contra h
              push Not at h
              exact hf0 (funext fun c ↦ Bool.eq_false_iff.2 (h c))
            exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
          have hN_le : N ≤ 4 * (k + 1) := by
            simpa [N] using (Finset.card_filter_le Finset.univ
              fun a : Fin (4 * (k + 1)) ↦ f a = true)
          obtain ⟨r, hr⟩ := hev
          have hj_lt : r - 1 < 2 * k + 2 := by omega
          let j : Fin (2 * k + 2) := ⟨r - 1, hj_lt⟩
          have hN_eq : N = 2 * (j.1 + 1) := by simp [j]; omega
          have hpow1 : (-1 : ℝ) ^ N = 1 := by
            rw [hr, ← two_mul, pow_mul]; norm_num
          have hcas : ((cliffordCasimir hD x).restrictScalars ℝ) (chiralCliffordMask hD x e f) =
              (4 * ((j : ℝ) + 1) - 4 * (k + 1 : ℝ)) • chiralCliffordMask hD x e f := by
            change cliffordCasimir hD x (chiralCliffordMask hD x e f) = _
            rw [cliffordCasimir_chiralCliffordMask hD x e f]
            congr 1
            change (-1 : ℝ) ^ N * (2 * (N : ℝ) - 4 * (k + 1 : ℝ)) = _
            rw [hpow1, one_mul, hN_eq]
            push_cast
            ring
          have hP_f : P (chiralCliffordMask hD x e f) =
              ((4 * ((j : ℝ) + 1))⁻¹) • chiralCliffordMask hD x e f := by
            rw [show P = Polynomial.aeval ((cliffordCasimir hD x).restrictScalars ℝ)
              (derivationPolyn k) from rfl,
              aeval_clm_eq_smul ((cliffordCasimir hD x).restrictScalars ℝ) (derivationPolyn k)
                (chiralCliffordMask hD x e f) (4 * ((j : ℝ) + 1) - 4 * (k + 1 : ℝ)) hcas,
              derivationPolyn_eval_even]
          have hsum_f : -∑ a : Fin (4 * (k + 1)),
              (chiralCliffordMask hD x e f * chiralClifford hD x (e a) -
                chiralClifford hD x (e a) * chiralCliffordMask hD x e f) *
                chiralClifford hD x (e a) =
              (4 * ((j : ℝ) + 1)) • chiralCliffordMask hD x e f := by
            have hterm_a : ∀ a : Fin (4 * (k + 1)),
                -((chiralCliffordMask hD x e f * chiralClifford hD x (e a) -
                  chiralClifford hD x (e a) * chiralCliffordMask hD x e f) *
                  chiralClifford hD x (e a)) =
                (if f a then (2 : ℝ) else 0) • chiralCliffordMask hD x e f := fun a ↦ by
              have hcomm := chiralClifford_comm_chiralCliffordMask hD x e.orthonormal f a
              have hsq : chiralClifford hD x (e a) * chiralClifford hD x (e a) =
                  -ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) :=
                chiralClifford_comp_self_of_norm_one hD x (e.orthonormal.1 a)
              by_cases hfa : f a = true
              · have hpow_m : (-1 : ℝ) ^ (N - 1) = -1 := by
                  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
                  have hm_odd : N - 1 = 2 * j.1 + 1 := by omega
                  change (-1 : ℝ) ^ (N - 1) = -1
                  rw [hm_odd, pow_add, pow_mul]; norm_num
                simp only [hfa, ↓reduceIte]
                have hc : chiralClifford hD x (e a) * chiralCliffordMask hD x e f =
                    -(chiralCliffordMask hD x e f * chiralClifford hD x (e a)) := by
                  simpa [hfa, N, hpow_m] using hcomm
                rw [hc, sub_neg_eq_add, ← two_smul ℝ, smul_mul_assoc, mul_assoc, hsq, mul_neg,
                  mul_id_clm, smul_neg, neg_neg]
              · have hfa' : f a = false := Bool.eq_false_iff.2 hfa
                simp only [hfa', Bool.false_eq_true, ↓reduceIte, zero_smul]
                have hc : chiralClifford hD x (e a) * chiralCliffordMask hD x e f =
                    chiralCliffordMask hD x e f * chiralClifford hD x (e a) := by
                  simpa [hfa', N, hpow1] using hcomm
                rw [hc, sub_self, zero_mul, neg_zero]
            rw [← Finset.sum_neg_distrib]
            simp_rw [hterm_a, ← Finset.sum_smul]
            congr 1
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
              mul_zero, add_zero]
            change (N : ℝ) * 2 = 4 * ((j : ℝ) + 1)
            rw [hN_eq]
            push_cast
            ring
          rw [hP_f]
          simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← Finset.smul_sum, ← smul_neg,
            hsum_f, smul_smul]
          have hnz : (4 * ((j : ℝ) + 1)) ≠ 0 := by positivity
          rw [inv_mul_cancel₀ hnz, one_smul]
        · rw [odd_mask_coord_of_even_end hD x e M_op hM_even f hev, zero_smul, zero_smul]
    rw [hB_exp]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_sub_distrib, ← smul_sub]
    rw [Finset.sum_comm]
    have hswap : -(∑ x_1 : Fin (4 * (k + 1)) → Bool, ∑ a : Fin (4 * (k + 1)),
        b.repr M_op.toLinearMap x_1 •
          ((P (chiralCliffordMask hD x e x_1) * chiralClifford hD x (e a) -
            chiralClifford hD x (e a) * P (chiralCliffordMask hD x e x_1)) *
            chiralClifford hD x (e a))) =
        ∑ f : Fin (4 * (k + 1)) → Bool,
          b.repr M_op.toLinearMap f •
            (-∑ a : Fin (4 * (k + 1)),
              (P (chiralCliffordMask hD x e f) * chiralClifford hD x (e a) -
                chiralClifford hD x (e a) * P (chiralCliffordMask hD x e f)) *
                chiralClifford hD x (e a)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [smul_neg]
      congr 1
      rw [Finset.smul_sum]
    rw [hswap]
    simp_rw [hterm]
    exact hM_exp.symm
  let Ψ : TangentSpace I x →ₗ[ℝ] ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    { toFun := fun u ↦ Φ u - (B * chiralClifford hD x u - chiralClifford hD x u * B)
      map_add' := fun u₁ u₂ ↦ by
        simp only [map_add, mul_add, add_mul]
        abel
      map_smul' := fun r u ↦ by
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub, RingHom.id_apply] }
  have hΨ_odd : ∀ u, (spinChirality hD x).comp (Ψ u) = -((Ψ u).comp (spinChirality hD x)) := by
    intro u
    have hcomm_u :
        (spinChirality hD x).comp (B * chiralClifford hD x u - chiralClifford hD x u * B) =
          -((B * chiralClifford hD x u - chiralClifford hD x u * B).comp (spinChirality hD x)) := by
      have hc := spinChirality_comp_chiralClifford hD x u
      have h1 : (spinChirality hD x).comp (B.comp (chiralClifford hD x u)) =
          -((B.comp (chiralClifford hD x u)).comp (spinChirality hD x)) := by
        rw [← ContinuousLinearMap.comp_assoc, hB_even, ContinuousLinearMap.comp_assoc, hc,
          ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc]
      have h2 : (spinChirality hD x).comp ((chiralClifford hD x u).comp B) =
          -(((chiralClifford hD x u).comp B).comp (spinChirality hD x)) := by
        rw [← ContinuousLinearMap.comp_assoc, hc, ContinuousLinearMap.neg_comp,
          ContinuousLinearMap.comp_assoc, hB_even, ← ContinuousLinearMap.comp_assoc]
      simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
      change (spinChirality hD x).comp (B.comp (chiralClifford hD x u)) -
          (spinChirality hD x).comp ((chiralClifford hD x u).comp B) =
        -((B.comp (chiralClifford hD x u)).comp (spinChirality hD x) -
          ((chiralClifford hD x u).comp B).comp (spinChirality hD x))
      rw [h1, h2]
      abel
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, hodd u, hcomm_u]
    abel
  have hΨ_anti : ∀ u, Ψ u * chiralClifford hD x u + chiralClifford hD x u * Ψ u = 0 := by
    intro u
    have hsq : ∃ r : ℝ, chiralClifford hD x u * chiralClifford hD x u =
        r • ContinuousLinearMap.id ℂ ((Spos ×ᵇ Sneg) x) :=
      ⟨-(‖u‖ ^ 2 : ℝ), chiralClifford_comp_self hD x u⟩
    obtain ⟨r, hr⟩ := hsq
    have hcomm_B : (B * chiralClifford hD x u - chiralClifford hD x u * B) *
          chiralClifford hD x u +
        chiralClifford hD x u * (B * chiralClifford hD x u - chiralClifford hD x u * B) = 0 := by
      rw [sub_mul, mul_sub, mul_assoc B, mul_assoc (chiralClifford hD x u) B,
        ← mul_assoc (chiralClifford hD x u) (chiralClifford hD x u) B, hr,
        mul_smul_comm, mul_id_clm, smul_mul_assoc, id_mul_clm]
      abel
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, sub_mul, mul_sub]
    calc Φ u * chiralClifford hD x u -
            (B * chiralClifford hD x u * chiralClifford hD x u -
              chiralClifford hD x u * B * chiralClifford hD x u) +
          (chiralClifford hD x u * Φ u -
            (chiralClifford hD x u * (B * chiralClifford hD x u) -
              chiralClifford hD x u * (chiralClifford hD x u * B)))
        = (Φ u * chiralClifford hD x u + chiralClifford hD x u * Φ u) -
            ((B * chiralClifford hD x u - chiralClifford hD x u * B) * chiralClifford hD x u +
              chiralClifford hD x u *
                (B * chiralClifford hD x u - chiralClifford hD x u * B)) := by
          simp only [sub_mul, mul_sub]; abel
      _ = 0 := by rw [hanti u, hcomm_B, sub_zero]
  have hΨ_zero : ∑ a : Fin (4 * (k + 1)), (Ψ (e a)).comp (chiralClifford hD x (e a)) = 0 := by
    change ∑ a : Fin (4 * (k + 1)),
      (Φ (e a) - (B * chiralClifford hD x (e a) - chiralClifford hD x (e a) * B)) *
        chiralClifford hD x (e a) = 0
    have h1 : ∑ a : Fin (4 * (k + 1)), Φ (e a) * chiralClifford hD x (e a) = -M_op := by
      simp [M_op]
      rfl
    have h2 : ∑ a : Fin (4 * (k + 1)),
        (B * chiralClifford hD x (e a) - chiralClifford hD x (e a) * B) *
          chiralClifford hD x (e a) = -M_op := by
      rw [← neg_inj, neg_neg]
      exact hB_contr
    calc ∑ a : Fin (4 * (k + 1)),
          (Φ (e a) - (B * chiralClifford hD x (e a) - chiralClifford hD x (e a) * B)) *
            chiralClifford hD x (e a)
        = (∑ a : Fin (4 * (k + 1)), Φ (e a) * chiralClifford hD x (e a)) -
            ∑ a : Fin (4 * (k + 1)),
              (B * chiralClifford hD x (e a) - chiralClifford hD x (e a) * B) *
                chiralClifford hD x (e a) := by
          simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [h1, h2, sub_self]
  have hΨ_eq := clifford_contraction_injective hD x e Ψ hΨ_odd hΨ_anti hΨ_zero
  have hv := LinearMap.congr_fun hΨ_eq v
  simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, sub_eq_zero] at hv
  exact hv.symm

/-- `cliffordDerivationPotential` is independent of the choice of orthonormal basis `e`. -/
theorem cliffordDerivationPotential_eq (hD : IsChiralSpinDiracPair o Dpos Dneg) (x : M)
    (e e' : OrthonormalBasis (Fin (4 * (k + 1))) ℝ (TangentSpace I x))
    (Φ : TangentSpace I x →ₗ[ℝ] ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x)) :
    cliffordDerivationPotential hD x e Φ = cliffordDerivationPotential hD x e' Φ := by
  let B_bilin : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      ((Spos ×ᵇ Sneg) x →L[ℂ] (Spos ×ᵇ Sneg) x) :=
    { toFun := fun u ↦
        { toFun := fun v ↦ (Φ u).comp (chiralClifford hD x v)
          map_add' := fun v₁ v₂ ↦ by rw [map_add, ContinuousLinearMap.comp_add]
          map_smul' := fun r v ↦ by
            rw [map_smul, ContinuousLinearMap.comp_smul, RingHom.id_apply] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp }
  have hM : (∑ a : Fin (4 * (k + 1)), (Φ (e a)).comp (chiralClifford hD x (e a))) =
      ∑ a : Fin (4 * (k + 1)), (Φ (e' a)).comp (chiralClifford hD x (e' a)) :=
    OrthonormalBasis.sum_bilin_eq e e' B_bilin
  simp only [cliffordDerivationPotential, hM]

end CliffordAlgebra

end IndexTheory
