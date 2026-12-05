module


public import PaperLib.RepresentationTheory.HeckeAlgebra.CylinderMarkovTrace
public import TauCeti.Algebra.TypeAHeckeAlgebra.TemperleyLieb
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generalized Temperley–Lieb Quotient of Type B and Trace Factorization

Let $R$ be a commutative ring, $u \in R^\times$ a unit, $z \in R$ a braiding trace parameter, and
$s : \mathbb{Z} \to R$ a family of loop trace parameters with $s_0 = 1$. Building on the
Lambropoulou Markov trace `markovTrace` from
`PaperLib.RepresentationTheory.HeckeAlgebra.CylinderMarkovTrace`, this module defines the
generalized Temperley–Lieb algebra $\mathcal{TL}_{1,n}(u)$ and proves the exact trace evaluations
and necessary and sufficient factorization conditions onto $\mathcal{TL}_{1,n}(u)$.

## Main declarations

* `HeckeAlgebra.GeneralizedTypeB.sigmaRelator`,
  `HeckeAlgebra.GeneralizedTypeB.sigmaIdeal`,
  `HeckeAlgebra.GeneralizedTypeB.TemperleyLiebTypeB`,
  `HeckeAlgebra.GeneralizedTypeB.toTemperleyLiebTypeB`: Temperley–Lieb cubic relators and quotient
  algebra $\mathcal{TL}_{1,n}(u)$.
* `HeckeAlgebra.GeneralizedTypeB.IsKauffmanLoopSeq`,
  `HeckeAlgebra.GeneralizedTypeB.markovTrace_sigmaRelator`,
  `HeckeAlgebra.GeneralizedTypeB.markovTrace_t_zpow_conjLoop_two_sigmaRelator`,
  `HeckeAlgebra.GeneralizedTypeB.markovTrace_triple_conjLoop_sigmaRelator`,
  `HeckeAlgebra.GeneralizedTypeB.markovTrace_eq_zero_of_mem_sigmaIdeal`,
  `HeckeAlgebra.GeneralizedTypeB.tlMarkovTrace`,
  `HeckeAlgebra.GeneralizedTypeB.isKauffmanLoopSeq_of_markovTrace_vanishes`,
  `HeckeAlgebra.GeneralizedTypeB.markovTrace_vanishes_on_sigmaIdeal_iff`: exact trace formulas and
  factorization theorems.
-/

public section
namespace HeckeAlgebra.GeneralizedTypeB
section Helpers
variable {R : Type*} [CommRing R] (u : Rˣ)
private noncomputable def conjByUnit {A : Type*} [Ring A] [Algebra R A] (c : Aˣ) : A →ₐ[R] A where
  toFun x := (c : A) * x * ↑c⁻¹
  map_one' := by rw [mul_one, Units.mul_inv]
  map_mul' x y := by
    calc (c : A) * (x * y) * ↑c⁻¹ = (c : A) * x * ((↑c⁻¹ * (c : A)) * y) * ↑c⁻¹ := by
          rw [Units.inv_mul, one_mul]; simp only [mul_assoc]
      _ = ((c : A) * x * ↑c⁻¹) * ((c : A) * y * ↑c⁻¹) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes _ (c : A), mul_assoc, Units.mul_inv, mul_one]

private lemma conjByUnit_apply {A : Type*} [Ring A] [Algebra R A] (c : Aˣ) (x : A) :
    conjByUnit (R := R) c x = (c : A) * x * ↑c⁻¹ := rfl

private lemma stage_linearMap_ext {d : ℕ} {M : Type*} [AddCommMonoid M] [Module R M]
    {F G : GeneralizedTypeB R u (d + 2) →ₗ[R] M}
    (hconj : ∀ (a : GeneralizedTypeB R u (d + 1)) (k : ℤ), F (strandIncl R u (d + 1) a *
          ((unitConjLoop u (Fin.last (d + 1)) ^ k : (GeneralizedTypeB R u (d + 2))ˣ) :
            GeneralizedTypeB R u (d + 2))) = G (strandIncl R u (d + 1) a *
          ((unitConjLoop u (Fin.last (d + 1)) ^ k : (GeneralizedTypeB R u (d + 2))ˣ) :
            GeneralizedTypeB R u (d + 2)))) (hlastG : ∀ (a b : GeneralizedTypeB R u (d + 1)),
      F (strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) b) =
        G (strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) b)) :
    F = G := by
  suffices F.comp (conjLoopCosetEquiv R u (d + 1)).toLinearMap =
      G.comp (conjLoopCosetEquiv R u (d + 1)).toLinearMap by
    refine LinearMap.ext fun x ↦ ?_
    have hx := LinearMap.congr_fun this ((conjLoopCosetEquiv R u (d + 1)).symm x)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hx
  refine Finsupp.lhom_ext' fun ⟨k, m⟩ ↦ LinearMap.ext fun a ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
    conjLoopCosetEquiv_single]
  by_cases hm : m.1 = d + 1
  · have hm' : m = Fin.last (d + 1) := Fin.ext hm
    subst hm'
    simpa only [Fin.val_last, cosetRep_self, mul_one] using hconj a k
  · have hle : m.1 ≤ d := by omega
    have hrew : strandIncl R u (d + 1) a *
        ((unitConjLoop u (Fin.last (d + 1)) ^ k : (GeneralizedTypeB R u (d + 2))ˣ) :
          GeneralizedTypeB R u (d + 2)) * cosetRep u (d + 1) m.1 =
        strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1)
            (((unitConjLoop u (Fin.last d) ^ k : (GeneralizedTypeB R u (d + 1))ˣ) :
              GeneralizedTypeB R u (d + 1)) * cosetRep u d m.1) := by
      rw [cosetRep_succ u hle, ← mul_assoc, mul_assoc (strandIncl R u (d + 1) a),
        conjLoop_last_zpow_mul_g_last u k, ← strandIncl_unitConjLoop_zpow u (Fin.last d) k,
        map_mul (strandIncl R u (d + 1))]
      simp only [mul_assoc]
    rw [hrew]
    exact hlastG a _

private lemma mul_comm_stage_one (x y : GeneralizedTypeB R u 1) : x * y = y * x := by
  have hscalar : ∀ a : GeneralizedTypeB R u 0,
      strandIncl R u 0 a = algebraMap R _ ((algEquivZero R u).symm a) := by
    have heq : strandIncl R u 0 =
        (Algebra.ofId R (GeneralizedTypeB R u 1)).comp (algEquivZero R u).symm.toAlgHom :=
      hom_ext_zero
    exact fun a ↦ AlgHom.congr_fun heq a
  obtain ⟨vx, rfl⟩ := (conjLoopCosetEquiv R u 0).surjective x
  obtain ⟨vy, rfl⟩ := (conjLoopCosetEquiv R u 0).surjective y
  induction vx using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => rw [map_add, add_mul, mul_add, h₁, h₂]
  | single px ax =>
    induction vy using Finsupp.induction_linear with
    | zero => simp
    | add w₁ w₂ h₁ h₂ => rw [map_add, mul_add, add_mul, h₁, h₂]
    | single py ay =>
      rcases px with ⟨kx, mx⟩
      rcases py with ⟨ky, my⟩
      have hmx : mx = Fin.last 0 := Fin.eq_zero mx
      have hmy : my = Fin.last 0 := Fin.eq_zero my; subst hmx hmy
      simp only [conjLoopCosetEquiv_single, Fin.val_last, cosetRep_self, mul_one, hscalar]
      rw [← Algebra.smul_def, ← Algebra.smul_def, smul_mul_smul_comm, smul_mul_smul_comm,
        ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, add_comm kx ky,
        mul_comm ((algEquivZero R u).symm ax)]

private lemma lastG_mul_strandIncl_conjLoop_mul_lastG (d : ℕ) (k : ℤ) :
    g (R := R) (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1)
        (((unitConjLoop u (Fin.last d) ^ k : (GeneralizedTypeB R u (d + 1))ˣ) :
          GeneralizedTypeB R u (d + 1))) * g (n := d + 2) u (Fin.last d) =
    ((unitConjLoop u (Fin.last (d + 1)) ^ k : (GeneralizedTypeB R u (d + 2))ˣ) :
      GeneralizedTypeB R u (d + 2)) +
    ((u : R) - ↑u⁻¹) • (g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1)
          (((unitConjLoop u (Fin.last d) ^ k : (GeneralizedTypeB R u (d + 1))ˣ) :
            GeneralizedTypeB R u (d + 1)))) := by
  have htp : ((unitConjLoop (R := R) u (Fin.last (d + 1)) ^ k : (GeneralizedTypeB R u (d + 2))ˣ) :
      GeneralizedTypeB R u (d + 2)) =
      g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) ↑(unitConjLoop u (Fin.last d) ^ k) *
        (g (n := d + 2) u (Fin.last d) - algebraMap R _ ((u : R) - ↑u⁻¹)) := by
    have hu : unitConjLoop (R := R) u (Fin.last (d + 1)) ^ k =
        unitG (n := d + 2) u (Fin.last d) * unitConjLoop u (Fin.last d).castSucc ^ k *
          (unitG (n := d + 2) u (Fin.last d))⁻¹ := by
      rw [← conj_zpow]; congr 1; exact unitConjLoop_succ u (Fin.last d)
    have hval := congrArg Units.val hu
    simpa only [Units.val_mul, val_unitG, val_inv_unitG, strandIncl_unitConjLoop_zpow] using hval
  rw [htp, mul_sub, ← Algebra.commutes, ← Algebra.smul_def, sub_add_cancel]

private lemma markovTrace_incl_mul_lastG_mul_incl {z : R} {s : ℤ → R} (hs : s 0 = 1) {d : ℕ}
    (a b : GeneralizedTypeB R u (d + 1)) : markovTrace R u z s (d + 2)
      (strandIncl R u (d + 1) a * g (n := d + 2) u (Fin.last d) * strandIncl R u (d + 1) b) =
      z * markovTrace R u z s (d + 1) (b * a) := by
  have htr := isMarkovTraceTower_markovTrace u z s hs
  rw [htr.mul_comm (d + 2) (_ * _), ← mul_assoc, ← map_mul, htr.map_mul_lastG]
end Helpers
/-! ### 3. Generalized Temperley–Lieb Algebra of Type B and Trace Factorization -/
section TemperleyLieb
variable {R : Type*} [CommRing R] (u : Rˣ)
/-- The Temperley–Lieb cubic relator
$\sigma_{i,i+1}(u) = 1 + u(g_i + g_{i+1}) + u^2(g_i g_{i+1} + g_{i+1} g_i) + u^3 g_i g_{i+1} g_i$
in `GeneralizedTypeB R u n` for `i : Fin (n - 2)`. -/
noncomputable def sigmaRelator {n : ℕ} (i : Fin (n - 2)) : GeneralizedTypeB R u n :=
  let g₁ := g u ⟨i.1, by omega⟩
  let g₂ := g u ⟨i.1 + 1, by omega⟩
  1 + (u : R) • (g₁ + g₂) + ((u : R) ^ 2) • (g₁ * g₂ + g₂ * g₁) + ((u : R) ^ 3) • (g₁ * g₂ * g₁)

/-- `sigmaRelator u i` agrees with the image under `typeAHom R u n` of Jones's relation (11.6)
`TauCeti.TypeAHeckeAlgebra.jonesRelator`. -/
theorem sigmaRelator_eq_typeAHom_jonesRelator {n : ℕ} (i : Fin (n - 2)) :
    sigmaRelator (R := R) u i = typeAHom R u n
        (TauCeti.TypeAHeckeAlgebra.jonesRelator u ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) := by
  simp only [sigmaRelator, TauCeti.TypeAHeckeAlgebra.jonesRelator_def, map_add, map_one,
    map_mul, map_smul, typeAHom_T, smul_add, smul_mul_smul_comm]
  match_scalars <;> ring

/-- Strand inclusion preserves `sigmaRelator`. -/
@[simp]
theorem strandIncl_sigmaRelator {n : ℕ} (i : Fin (n - 2)) : strandIncl R u n (sigmaRelator u i) =
      sigmaRelator (n := n + 1) u ⟨i.1, by omega⟩ := by
  simp [sigmaRelator]

/-- Factorization `sigmaRelator u 0 = V₀ + u • (V₀ * g_1 * V₀)` in `GeneralizedTypeB R u 3`, where
`V₀ = 1 + u • g_0`. -/
private lemma sigmaRelator_zero_eq_V0 : sigmaRelator (R := R) (n := 3) u ⟨0, by decide⟩ =
      strandIncl R u 2 (1 + (u : R) • g (n := 2) u ⟨0, by decide⟩) +
        (u : R) • (strandIncl R u 2 (1 + (u : R) • g (n := 2) u ⟨0, by decide⟩) *
          g (n := 3) u (Fin.last 1) *
          strandIncl R u 2 (1 + (u : R) • g (n := 2) u ⟨0, by decide⟩)) := by
  simp only [sigmaRelator, show (Fin.last 1 : Fin 2) = ⟨1, by decide⟩ from rfl,
    show (⟨0 + 1, by omega⟩ : Fin 2) = ⟨1, by decide⟩ from rfl,
    show (u : R) ^ 2 = (u : R) * (u : R) by ring,
    show (u : R) ^ 3 = (u : R) * ((u : R) * (u : R)) by ring,
    map_add, map_one, map_smul, strandIncl_g, add_mul, mul_add, one_mul,
    mul_one, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  abel

private lemma g_mul_V0 :
    g (R := R) (n := 2) u ⟨0, by decide⟩ * (1 + (u : R) • g (n := 2) u ⟨0, by decide⟩) =
      (u : R) • (1 + (u : R) • g (n := 2) u ⟨0, by decide⟩) := by
  have hu : (u : R) * ↑u⁻¹ = 1 := Units.mul_inv u
  rw [mul_add, mul_one, mul_smul_comm, g_mul_self, smul_add, smul_add, smul_smul, smul_smul,
    show (u : R) * ((u : R) - ↑u⁻¹) = (u : R) * (u : R) - 1 by linear_combination -hu,
    sub_smul, one_smul]
  abel

private lemma V0_mul_g :
    (1 + (u : R) • g (R := R) (n := 2) u ⟨0, by decide⟩) * g (n := 2) u ⟨0, by decide⟩ =
      (u : R) • (1 + (u : R) • g (n := 2) u ⟨0, by decide⟩) := by
  have hu : (u : R) * ↑u⁻¹ = 1 := Units.mul_inv u
  rw [add_mul, one_mul, smul_mul_assoc, g_mul_self, smul_add, smul_add, smul_smul, smul_smul,
    show (u : R) * ((u : R) - ↑u⁻¹) = (u : R) * (u : R) - 1 by linear_combination -hu,
    sub_smul, one_smul]
  abel

private lemma V0_mul_conjLoop_one_zpow_mul_V0 (m : ℤ) :
    (1 + (u : R) • g (n := 2) u ⟨0, by decide⟩) *
      ((unitConjLoop u (Fin.last 0).succ ^ m : (GeneralizedTypeB R u 2)ˣ) :
        GeneralizedTypeB R u 2) * (1 + (u : R) • g (n := 2) u ⟨0, by decide⟩) =
    (1 + (u : R) • g (n := 2) u ⟨0, by decide⟩) *
      ((unitT (n := 1) u ^ m : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2) *
      (1 + (u : R) • g (n := 2) u ⟨0, by decide⟩) := by
  set V₀ : GeneralizedTypeB R u 2 := 1 + (u : R) • g (n := 2) u ⟨0, by decide⟩
  have hg_inv_V0 : (↑(unitG (R := R) (n := 2) u ⟨0, by decide⟩)⁻¹ : GeneralizedTypeB R u 2) * V₀ =
      (↑u⁻¹ : R) • V₀ := by
    rw [val_inv_unitG, sub_mul, ← Algebra.smul_def, g_mul_V0, ← sub_smul]
    congr 1
    ring
  have htp : ((unitConjLoop (R := R) u (Fin.last 0).succ ^ m : (GeneralizedTypeB R u 2)ˣ) :
      GeneralizedTypeB R u 2) = g (n := 2) u ⟨0, by decide⟩ *
        ((unitT (n := 1) u ^ m : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2) *
        (↑(unitG (n := 2) u ⟨0, by decide⟩)⁻¹ : GeneralizedTypeB R u 2) := by
    have hu : unitConjLoop (R := R) u (Fin.last 0).succ ^ m =
        unitG (n := 2) u ⟨0, by decide⟩ * unitT (n := 1) u ^ m *
          (unitG (n := 2) u ⟨0, by decide⟩)⁻¹ := by
      rw [← conj_zpow, unitConjLoop_succ,
        show (Fin.last 0 : Fin 1).castSucc = 0 from rfl, unitConjLoop_zero,
        show (Fin.last 0 : Fin 1) = ⟨0, by decide⟩ from rfl, conj_zpow]
    simpa only [Units.val_mul, val_unitG] using congrArg Units.val hu
  calc V₀ * _ * V₀ = (V₀ * g u ⟨0, by decide⟩) *
          ((unitT (n := 1) u ^ m : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2) *
          ((↑(unitG (n := 2) u ⟨0, by decide⟩)⁻¹ : GeneralizedTypeB R u 2) * V₀) := by
        rw [htp]; simp only [mul_assoc]
    _ = _ := by
        rw [V0_mul_g, hg_inv_V0, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
          Units.inv_mul, one_smul]

private lemma g_mul_sigmaRelator {n : ℕ} (i : Fin (n - 2)) :
    g (R := R) u ⟨i.1, by omega⟩ * sigmaRelator u i = (u : R) • sigmaRelator u i ∧
    sigmaRelator (R := R) u i * g u ⟨i.1, by omega⟩ = (u : R) • sigmaRelator u i ∧
    g (R := R) u ⟨i.1 + 1, by omega⟩ * sigmaRelator u i = (u : R) • sigmaRelator u i ∧
    sigmaRelator (R := R) u i * g u ⟨i.1 + 1, by omega⟩ = (u : R) • sigmaRelator u i := by
  have hu : (u : R) * ↑u⁻¹ = 1 := Units.mul_inv u
  have hT_U : ∀ j : Fin (n - 1), TauCeti.TypeAHeckeAlgebra.T (R := R) u j *
        (TauCeti.TypeAHeckeAlgebra.T u j + algebraMap R _ (↑u⁻¹ : R)) =
      (u : R) • (TauCeti.TypeAHeckeAlgebra.T u j + algebraMap R _ (↑u⁻¹ : R)) := fun j ↦ by
    rw [mul_add, TauCeti.TypeAHeckeAlgebra.T_mul_self, ← Algebra.commutes, ← Algebra.smul_def,
      Algebra.algebraMap_eq_smul_one, smul_add, smul_smul, hu, one_smul]
    match_scalars <;> ring
  have hU_T : ∀ j : Fin (n - 1),
      (TauCeti.TypeAHeckeAlgebra.T (R := R) u j + algebraMap R _ (↑u⁻¹ : R)) *
        TauCeti.TypeAHeckeAlgebra.T u j =
      (u : R) • (TauCeti.TypeAHeckeAlgebra.T u j + algebraMap R _ (↑u⁻¹ : R)) := fun j ↦ by
    rw [add_mul, TauCeti.TypeAHeckeAlgebra.T_mul_self, ← Algebra.smul_def,
      Algebra.algebraMap_eq_smul_one, smul_add, smul_smul, hu, one_smul]
    match_scalars <;> ring
  set j₁ : Fin (n - 1) := ⟨i.1, by omega⟩
  set j₂ : Fin (n - 1) := ⟨i.1 + 1, by omega⟩
  have hj1_left : TauCeti.TypeAHeckeAlgebra.T (R := R) u j₁ *
      TauCeti.TypeAHeckeAlgebra.jonesRelator u j₁ j₂ =
      (u : R) • TauCeti.TypeAHeckeAlgebra.jonesRelator u j₁ j₂ := by
    rw [TauCeti.TypeAHeckeAlgebra.jonesRelator_eq_smul, mul_smul_comm, mul_sub,
      ← mul_assoc (TauCeti.TypeAHeckeAlgebra.T u j₁),
      ← mul_assoc (TauCeti.TypeAHeckeAlgebra.T u j₁), hT_U j₁, smul_mul_assoc, smul_mul_assoc,
      ← smul_sub, smul_comm]
  have hj1_right : TauCeti.TypeAHeckeAlgebra.jonesRelator (R := R) u j₁ j₂ *
      TauCeti.TypeAHeckeAlgebra.T u j₁ =
      (u : R) • TauCeti.TypeAHeckeAlgebra.jonesRelator u j₁ j₂ := by
    rw [TauCeti.TypeAHeckeAlgebra.jonesRelator_eq_smul, smul_mul_assoc, sub_mul,
      mul_assoc (_ * _), hU_T j₁, mul_smul_comm, ← smul_sub, smul_comm]
  have hsymm : TauCeti.TypeAHeckeAlgebra.jonesRelator (R := R) u j₁ j₂ =
      TauCeti.TypeAHeckeAlgebra.jonesRelator u j₂ j₁ :=
    TauCeti.TypeAHeckeAlgebra.jonesRelator_comm (Or.inl rfl)
  have hj2_left : TauCeti.TypeAHeckeAlgebra.T (R := R) u j₂ *
      TauCeti.TypeAHeckeAlgebra.jonesRelator u j₁ j₂ =
      (u : R) • TauCeti.TypeAHeckeAlgebra.jonesRelator u j₁ j₂ := by
    rw [hsymm, TauCeti.TypeAHeckeAlgebra.jonesRelator_eq_smul, mul_smul_comm, mul_sub,
      ← mul_assoc (TauCeti.TypeAHeckeAlgebra.T u j₂),
      ← mul_assoc (TauCeti.TypeAHeckeAlgebra.T u j₂), hT_U j₂, smul_mul_assoc, smul_mul_assoc,
      ← smul_sub, smul_comm]
  have hj2_right : TauCeti.TypeAHeckeAlgebra.jonesRelator (R := R) u j₁ j₂ *
      TauCeti.TypeAHeckeAlgebra.T u j₂ =
      (u : R) • TauCeti.TypeAHeckeAlgebra.jonesRelator u j₁ j₂ := by
    rw [hsymm, TauCeti.TypeAHeckeAlgebra.jonesRelator_eq_smul, smul_mul_assoc, sub_mul,
      mul_assoc (_ * _), hU_T j₂, mul_smul_comm, ← smul_sub, smul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sigmaRelator_eq_typeAHom_jonesRelator, ← typeAHom_T, ← map_mul, hj1_left, map_smul]
  · rw [sigmaRelator_eq_typeAHom_jonesRelator, ← typeAHom_T, ← map_mul, hj1_right, map_smul]
  · rw [sigmaRelator_eq_typeAHom_jonesRelator, ← typeAHom_T, ← map_mul, hj2_left, map_smul]
  · rw [sigmaRelator_eq_typeAHom_jonesRelator, ← typeAHom_T, ← map_mul, hj2_right, map_smul]

/-- Adjacent `sigmaRelator` elements are conjugate in `(GeneralizedTypeB R u n)ˣ`. -/
private lemma conj_sigmaRelator_succ {n : ℕ} (k : ℕ) (hk : k + 3 < n) :
    ∃ B : (GeneralizedTypeB R u n)ˣ, conjByUnit (R := R) B (sigmaRelator u ⟨k, by omega⟩) =
        sigmaRelator u ⟨k + 1, by omega⟩ := by
  set g₀ : (GeneralizedTypeB R u n)ˣ := unitG u ⟨k, by omega⟩
  set g₁ : (GeneralizedTypeB R u n)ˣ := unitG u ⟨k + 1, by omega⟩
  set g₂ : (GeneralizedTypeB R u n)ˣ := unitG u ⟨k + 2, by omega⟩
  refine ⟨g₀ * g₁ * g₂, ?_⟩
  have hbr01 : g₀ * g₁ * g₀ = g₁ * g₀ * g₁ := Units.ext <| by
      simp only [g₀, g₁, Units.val_mul, val_unitG]; exact g_braid (u := u) (Or.inl rfl)
  have hbr12 : g₁ * g₂ * g₁ = g₂ * g₁ * g₂ := Units.ext <| by
      simp only [g₁, g₂, Units.val_mul, val_unitG]; exact g_braid (u := u) (Or.inl rfl)
  have hc02 : g₂ * g₀ = g₀ * g₂ := Units.ext <| by
      simp only [g₀, g₂, Units.val_mul, val_unitG]
      exact (commute_g (u := u) (n := n) (Or.inr (by dsimp; omega))).eq
  have hB0 : conjByUnit (R := R) (g₀ * g₁ * g₂) (g u ⟨k, by omega⟩) = g u ⟨k + 1, by omega⟩ := by
    have hu : (g₀ * g₁ * g₂) * g₀ = g₁ * (g₀ * g₁ * g₂) := by
      calc g₀ * g₁ * g₂ * g₀ = (g₀ * g₁ * g₀) * g₂ := by simp only [mul_assoc, hc02]
        _ = g₁ * (g₀ * g₁ * g₂) := by rw [hbr01]; simp only [mul_assoc]
    rw [conjByUnit_apply, ← val_unitG u ⟨k, by omega⟩, ← val_unitG u ⟨k + 1, by omega⟩]
    simpa only [g₀, g₁, Units.val_mul] using congrArg Units.val (mul_inv_eq_iff_eq_mul.mpr hu)
  have hB1 : conjByUnit (R := R) (g₀ * g₁ * g₂) (g u ⟨k + 1, by omega⟩) =
      g u ⟨k + 2, by omega⟩ := by
    have hu : (g₀ * g₁ * g₂) * g₁ = g₂ * (g₀ * g₁ * g₂) := by
      calc g₀ * g₁ * g₂ * g₁ = (g₀ * g₂) * g₁ * g₂ := by simp only [mul_assoc, hbr12]
        _ = g₂ * (g₀ * g₁ * g₂) := by rw [← hc02]; simp only [mul_assoc]
    rw [conjByUnit_apply, ← val_unitG u ⟨k + 1, by omega⟩, ← val_unitG u ⟨k + 2, by omega⟩]
    simpa only [g₁, g₂, Units.val_mul] using congrArg Units.val (mul_inv_eq_iff_eq_mul.mpr hu)
  simp only [sigmaRelator, map_add, map_one, map_smul, map_mul, hB0, hB1]

variable (R) in
/-- Two-sided ideal of `GeneralizedTypeB R u n` generated by all Temperley–Lieb cubic relators
$\sigma_{i,i+1}(u)$. -/
noncomputable def sigmaIdeal (n : ℕ) : TwoSidedIdeal (GeneralizedTypeB R u n) :=
  TwoSidedIdeal.span (Set.range (sigmaRelator (R := R) (n := n) u))

variable (R) in
/-- The generalized Temperley–Lieb algebra of type $B$, $\mathcal{TL}_{1,n}(u)$, defined as the
quotient of $\mathcal{H}_{1,n}(u)$ by the two-sided ideal `sigmaIdeal R u n`. -/
noncomputable abbrev TemperleyLiebTypeB (n : ℕ) : Type _ := (sigmaIdeal R u n).ringCon.Quotient

variable (R) in
/-- Canonical surjective quotient $R$-algebra homomorphism
$\mathcal{H}_{1,n}(u) \twoheadrightarrow \mathcal{TL}_{1,n}(u)$. -/
noncomputable def toTemperleyLiebTypeB (n : ℕ) :
    GeneralizedTypeB R u n →ₐ[R] TemperleyLiebTypeB R u n := (sigmaIdeal R u n).ringCon.mkₐ R

/-- Every cubic relator `sigmaRelator u i` belongs to `sigmaIdeal R u n`. -/
theorem sigmaRelator_mem_sigmaIdeal {n : ℕ} (i : Fin (n - 2)) :
    sigmaRelator (R := R) u i ∈ sigmaIdeal R u n :=
  TwoSidedIdeal.subset_span ⟨i, rfl⟩

/-- `toTemperleyLiebTypeB` kills every `sigmaRelator u i`. -/
@[simp]
theorem toTemperleyLiebTypeB_sigmaRelator {n : ℕ} (i : Fin (n - 2)) :
    toTemperleyLiebTypeB R u n (sigmaRelator u i) = 0 := by
  have hmem : sigmaRelator (R := R) u i ∈ sigmaIdeal R u n := sigmaRelator_mem_sigmaIdeal u i
  have hker := (TwoSidedIdeal.mem_ker (sigmaIdeal R u n).ringCon.mk' (x := sigmaRelator u i)).symm
  rw [TwoSidedIdeal.ker_ringCon_mk'] at hker
  exact hker.mpr hmem

/-- `toTemperleyLiebTypeB` is surjective. -/
theorem toTemperleyLiebTypeB_surjective (n : ℕ) :
    Function.Surjective (toTemperleyLiebTypeB R u n) := Quot.mk_surjective

/-- Predicate that a normalized loop trace parameter sequence $s : \mathbb{Z} \to R$ ($s_0 = 1$)
satisfies the Kauffman-bracket solid-torus two-step linear recurrence
$s_{k+1} + ((1 + u^2) s_1^2 - s_2) s_{k-1} = (1 + u^2) s_1 s_k$ for all $k \in \mathbb{Z}$. -/
def IsKauffmanLoopSeq (s : ℤ → R) : Prop := ∀ k : ℤ,
    s (k + 1) + ((1 + (u : R) ^ 2) * s 1 ^ 2 - s 2) * s (k - 1) = (1 + (u : R) ^ 2) * s 1 * s k

/-- Unfolding equivalence for `IsKauffmanLoopSeq`. -/
theorem isKauffmanLoopSeq_iff {s : ℤ → R} :
    IsKauffmanLoopSeq u s ↔ ∀ k : ℤ,
      s (k + 1) + ((1 + (u : R) ^ 2) * s 1 ^ 2 - s 2) * s (k - 1) =
        (1 + (u : R) ^ 2) * s 1 * s k := by
  rfl

/-- Exact evaluation of `markovTrace` on `t^k * (t'_2)^m * sigmaRelator u 0` in
`GeneralizedTypeB R u 3`:
$\mathrm{tr}_3(t^k (t'_2)^m \sigma_{0,1}(u)) = (u(1 + u^2)z + 1)(s_k s_m + u z s_{k+m})$. -/
theorem markovTrace_t_zpow_conjLoop_two_sigmaRelator {z : R} {s : ℤ → R} (hs : s 0 = 1) (k m : ℤ) :
    markovTrace R u z s 3
      (((unitT (n := 2) u ^ k : (GeneralizedTypeB R u 3)ˣ) : GeneralizedTypeB R u 3) *
        ((unitConjLoop u (Fin.last 2) ^ m : (GeneralizedTypeB R u 3)ˣ) : GeneralizedTypeB R u 3) *
        sigmaRelator u ⟨0, by decide⟩) =
    ((u : R) * (1 + (u : R) ^ 2) * z + 1) * (s k * s m + (u : R) * z * s (k + m)) := by
  have htr := isMarkovTraceTower_markovTrace u z s hs
  set V₀ : GeneralizedTypeB R u 2 := 1 + (u : R) • g (n := 2) u ⟨0, by decide⟩
  set tk : GeneralizedTypeB R u 2 :=
    ((unitT (n := 1) u ^ k : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2)
  have htk_map : strandIncl R u 2 tk =
      ((unitT (n := 2) u ^ k : (GeneralizedTypeB R u 3)ˣ) : GeneralizedTypeB R u 3) :=
    strandIncl_unitT_zpow u k
  have hcomm_V0 : Commute (((unitConjLoop u (Fin.last 2) ^ m : (GeneralizedTypeB R u 3)ˣ) :
        GeneralizedTypeB R u 3)) (strandIncl R u 2 V₀) := by
    have hcg : Commute (unitConjLoop (R := R) u (Fin.last 2)) (unitG (n := 3) u ⟨0, by decide⟩) :=
      Units.ext <| by
        simp only [Units.val_mul, val_unitConjLoop, val_unitG]
        exact (commute_conjLoop_g_of_lt u ⟨0, by decide⟩ (Fin.last 2) (by decide)).eq
    have hc_zpow : Commute (((unitConjLoop u (Fin.last 2) ^ m : (GeneralizedTypeB R u 3)ˣ) :
          GeneralizedTypeB R u 3)) (g (n := 3) u ⟨0, by decide⟩) := by
      rw [commute_iff_eq, ← val_unitG u ⟨0, by decide⟩]
      simpa only [Units.val_mul] using congrArg Units.val (hcg.zpow_left m).eq
    dsimp only [V₀]
    rw [map_add, map_one, map_smul, strandIncl_g]
    exact (Commute.one_right _).add_right (hc_zpow.smul_right _)
  have htr2_tpow_g : ∀ r : ℤ, markovTrace R u z s 2
        (((unitT (n := 1) u ^ r : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2) *
          g (n := 2) u (Fin.last 0)) = z * s r := fun r ↦ by
    have hr : ((unitT (n := 1) u ^ r : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2) =
        strandIncl R u 1
          (((unitT (n := 0) u ^ r : (GeneralizedTypeB R u 1)ˣ) : GeneralizedTypeB R u 1)) :=
      (strandIncl_unitT_zpow u r).symm
    have h1r : markovTrace R u z s 1
        (((unitT (n := 0) u ^ r : (GeneralizedTypeB R u 1)ˣ) : GeneralizedTypeB R u 1)) = s r := by
      have h := htr.map_mul_conjLoop 0 1 r
      simpa only [map_one, one_mul, show (Fin.last 0 : Fin 1) = 0 from rfl, unitConjLoop_zero,
        htr.map_one, mul_one] using h
    rw [hr, htr.map_mul_lastG, h1r]
  have htr2_tpow : ∀ r : ℤ, markovTrace R u z s 2
        (((unitT (n := 1) u ^ r : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2)) = s r :=
    fun r ↦ by
      rw [← strandIncl_unitT_zpow u r, htr.map_strandIncl]
      have h := htr.map_mul_conjLoop 0 1 r
      simpa only [map_one, one_mul, show (Fin.last 0 : Fin 1) = 0 from rfl, unitConjLoop_zero,
        htr.map_one, mul_one] using h
  have htr2_tp1 : ∀ r₁ r₂ : ℤ, markovTrace R u z s 2
        (((unitT (n := 1) u ^ r₁ : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2) *
          ((unitConjLoop u (Fin.last 0).succ ^ r₂ : (GeneralizedTypeB R u 2)ˣ) :
            GeneralizedTypeB R u 2)) = s r₁ * s r₂ := fun r₁ r₂ ↦ by
    rw [← strandIncl_unitT_zpow u r₁,
      show (Fin.last 0 : Fin 1).succ = Fin.last 1 from rfl, htr.map_mul_conjLoop,
      ← htr.map_strandIncl 1, strandIncl_unitT_zpow, htr2_tpow]
    ring
  have hpart1 : markovTrace R u z s 3
      (strandIncl R u 2 tk * ↑(unitConjLoop u (Fin.last 2) ^ m) * strandIncl R u 2 V₀) =
      s m * (s k + (u : R) * z * s k) := by
    rw [mul_assoc (strandIncl R u 2 tk), hcomm_V0.eq, ← mul_assoc, ← map_mul, htr.map_mul_conjLoop]
    dsimp only [V₀, tk]
    rw [mul_add, mul_one, mul_smul_comm, map_add, map_smul, smul_eq_mul, htr2_tpow k,
      show (⟨0, by decide⟩ : Fin 1) = Fin.last 0 from rfl, htr2_tpow_g k]; ring
  have hpart2 : markovTrace R u z s 3 (strandIncl R u 2 tk * ↑(unitConjLoop u (Fin.last 2) ^ m) *
        (strandIncl R u 2 V₀ * g (n := 3) u (Fin.last 1) * strandIncl R u 2 V₀)) =
      z * (s (k + m) + (u : R) * z * s (k + m) + (u : R) * z * s (k + m) +
        (u : R) ^ 2 * s k * s m + (u : R) * ((u : R) ^ 2 - 1) * z * s (k + m)) := by
    have hassoc : strandIncl R u 2 tk * ↑(unitConjLoop u (Fin.last 2) ^ m) *
        (strandIncl R u 2 V₀ * g (n := 3) u (Fin.last 1) * strandIncl R u 2 V₀) =
        strandIncl R u 2 (tk * V₀) * g (n := 3) u (Fin.last 1) *
          strandIncl R u 2 (↑(unitConjLoop u (Fin.last 1) ^ m) * V₀) := by
      calc _ = strandIncl R u 2 tk * (↑(unitConjLoop u (Fin.last 2) ^ m) * strandIncl R u 2 V₀) *
                g (n := 3) u (Fin.last 1) * strandIncl R u 2 V₀ := by simp only [mul_assoc]
        _ = strandIncl R u 2 (tk * V₀) *
              (↑(unitConjLoop u (Fin.last 2) ^ m) * g (n := 3) u (Fin.last 1)) *
              strandIncl R u 2 V₀ := by
            rw [hcomm_V0.eq, ← mul_assoc (strandIncl R u 2 tk), ← map_mul]
            simp only [mul_assoc]
        _ = strandIncl R u 2 (tk * V₀) * (g (n := 3) u (Fin.last 1) *
                (strandIncl R u 2 ↑(unitConjLoop u (Fin.last 1) ^ m) * strandIncl R u 2 V₀)) := by
            rw [conjLoop_last_zpow_mul_g_last u m, ← strandIncl_unitConjLoop_zpow u (Fin.last 1) m]
            simp only [mul_assoc]
        _ = _ := by rw [← map_mul, ← mul_assoc]
    rw [hassoc, htr.mul_comm 3 (_ * _), ← mul_assoc, ← map_mul, htr.map_mul_lastG]
    have hrot : markovTrace R u z s 2 (↑(unitConjLoop u (Fin.last 1) ^ m) * V₀ * (tk * V₀)) =
        markovTrace R u z s 2 (tk * (V₀ * ↑(unitConjLoop u (Fin.last 0).succ ^ m) * V₀)) := by
      rw [show (Fin.last 1 : Fin 2) = (Fin.last 0).succ from rfl]
      calc markovTrace R u z s 2 (↑(unitConjLoop u (Fin.last 0).succ ^ m) * V₀ * (tk * V₀))
          = markovTrace R u z s 2 ((↑(unitConjLoop u (Fin.last 0).succ ^ m) * V₀ * tk) * V₀) := by
            simp only [mul_assoc]
        _ = markovTrace R u z s 2 (V₀ * (↑(unitConjLoop u (Fin.last 0).succ ^ m) * V₀ * tk)) :=
            htr.mul_comm 2 _ V₀
        _ = markovTrace R u z s 2 ((V₀ * ↑(unitConjLoop u (Fin.last 0).succ ^ m) * V₀) * tk) := by
            simp only [mul_assoc]
        _ = _ := htr.mul_comm 2 _ tk
    rw [hrot, V0_mul_conjLoop_one_zpow_mul_V0 u m]
    congr 1
    dsimp only [V₀, tk]
    set g₀ := g (R := R) (n := 2) u ⟨0, by decide⟩
    set tk_el := ((unitT (n := 1) u ^ k : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2)
    set tm_el := ((unitT (n := 1) u ^ m : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2)
    have hexp : tk_el * ((1 + (u : R) • g₀) * tm_el * (1 + (u : R) • g₀)) =
        (tk_el * tm_el) + (u : R) • (tk_el * tm_el * g₀) +
          (u : R) • (tk_el * g₀ * tm_el) + ((u : R) ^ 2) • (tk_el * (g₀ * tm_el * g₀)) := by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
        smul_smul, pow_two, mul_assoc]
      abel
    have ht_comb : tk_el * tm_el =
        ((unitT (n := 1) u ^ (k + m) : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2) := by
      dsimp only [tk_el, tm_el]; rw [← Units.val_mul, ← zpow_add]
    have hg0_eq : g₀ = g (n := 2) u (Fin.last 0) := rfl
    have h3_tr : markovTrace R u z s 2 (tk_el * g₀ * tm_el) = z * s (k + m) := by
      rw [htr.mul_comm 2 (tk_el * g₀) tm_el, ← mul_assoc, show tm_el * tk_el = tk_el * tm_el by
          dsimp only [tk_el, tm_el]
          rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, add_comm m k],
        ht_comb, hg0_eq, htr2_tpow_g]
    have h4_tr : markovTrace R u z s 2 (tk_el * (g₀ * tm_el * g₀)) =
        s k * s m + ((u : R) - ↑u⁻¹) * z * s (k + m) := by
      have hmid : g₀ * tm_el * g₀ =
          ((unitConjLoop u (Fin.last 0).succ ^ m : (GeneralizedTypeB R u 2)ˣ) :
            GeneralizedTypeB R u 2) + ((u : R) - ↑u⁻¹) • (g₀ * tm_el) := by
        have h := lastG_mul_strandIncl_conjLoop_mul_lastG (R := R) u 0 m
        rwa [strandIncl_unitConjLoop_zpow,
          show (Fin.last 0 : Fin 1).castSucc = 0 from rfl, unitConjLoop_zero] at h
      rw [hmid, mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul,
        htr2_tp1 k m, ← mul_assoc tk_el g₀ tm_el, h3_tr]
      ring
    rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, h3_tr, h4_tr, ht_comb, htr2_tpow (k + m), hg0_eq,
      htr2_tpow_g (k + m)]
    have hu : (u : R) * ↑u⁻¹ = 1 := Units.mul_inv u
    linear_combination -((u : R) * z * s (k + m)) * hu
  rw [← htk_map, sigmaRelator_zero_eq_V0, mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul]
  change markovTrace R u z s 3 (strandIncl R u 2 tk * ↑(unitConjLoop u (Fin.last 2) ^ m) *
        strandIncl R u 2 V₀) +
      (u : R) * markovTrace R u z s 3 (strandIncl R u 2 tk * ↑(unitConjLoop u (Fin.last 2) ^ m) *
        (strandIncl R u 2 V₀ * g (n := 3) u (Fin.last 1) * strandIncl R u 2 V₀)) = _
  rw [hpart1, hpart2]
  ring

/-- Exact evaluation of `markovTrace` on `sigmaRelator u i` for every `n` and `i : Fin (n - 2)`:
$\mathrm{tr}_n(\sigma_{i,i+1}(u)) = (u z + 1)(u(1 + u^2)z + 1)$. -/
theorem markovTrace_sigmaRelator {z : R} {s : ℤ → R} (hs : s 0 = 1) {n : ℕ} (i : Fin (n - 2)) :
    markovTrace R u z s n (sigmaRelator u i) =
      ((u : R) * z + 1) * ((u : R) * (1 + (u : R) ^ 2) * z + 1) := by
  have htr := isMarkovTraceTower_markovTrace u z s hs
  suffices ∀ (m : ℕ) (j : Fin (m - 2)),
      markovTrace R u z s m (sigmaRelator u j) =
        ((u : R) * z + 1) * ((u : R) * (1 + (u : R) ^ 2) * z + 1) from this n i
  intro m
  induction m with
  | zero => intro j; exact Fin.elim0 j
  | succ m ih =>
    rcases m with _ | _ | d
    · intro j; exact Fin.elim0 j
    · intro j; exact Fin.elim0 j
    · rcases d with _ | d'
      · intro j
        have hj : j = ⟨0, by decide⟩ := Fin.eq_zero j; subst hj
        have h0 := markovTrace_t_zpow_conjLoop_two_sigmaRelator (z := z) u hs 0 0
        simp only [zpow_zero, Units.val_one, one_mul, add_zero, hs, mul_one] at h0
        linear_combination h0
      · intro j
        by_cases hj : j.1 = 0
        · have hj' : sigmaRelator (R := R) (n := d' + 4) u j =
              strandIncl R u (d' + 3) (sigmaRelator u ⟨0, by omega⟩) := by
            rw [strandIncl_sigmaRelator]
            exact congrArg (sigmaRelator u) (Fin.ext hj)
          rw [hj', htr.map_strandIncl]
          exact ih ⟨0, by omega⟩
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
          have hlt : k + 3 < d' + 4 := by have := j.2; omega
          obtain ⟨B, hB⟩ := conj_sigmaRelator_succ (R := R) u k hlt
          have hj_eq : j = ⟨k + 1, by omega⟩ := Fin.ext hk
          rw [hj_eq, ← hB, conjByUnit_apply, htr.mul_comm (d' + 4) (_ * _), ← mul_assoc,
            Units.inv_mul, one_mul]
          by_cases hk0 : k = 0
          · subst hk0
            have h0 : sigmaRelator (R := R) (n := d' + 4) u ⟨0, by omega⟩ =
                strandIncl R u (d' + 3) (sigmaRelator u ⟨0, by omega⟩) :=
              (strandIncl_sigmaRelator u ⟨0, by omega⟩).symm
            rw [h0, htr.map_strandIncl]
            exact ih ⟨0, by omega⟩
          · have hsub : sigmaRelator (R := R) (n := d' + 4) u ⟨k, by omega⟩ =
                strandIncl R u (d' + 3) (sigmaRelator u ⟨k, by omega⟩) :=
              (strandIncl_sigmaRelator u ⟨k, by omega⟩).symm
            rw [hsub, htr.map_strandIncl]
            exact ih ⟨k, by omega⟩

/-- Exact evaluation of `(1 + u^2) * tr_3(t^k * t'_1 * t'_2 * sigmaRelator u 0)` when
`u * (1 + u^2) * z + 1 = 0`: it equals the Kauffman-bracket loop recurrence defect
`s (k + 2) + ((1 + u^2) * s 1 ^ 2 - s 2) * s k - (1 + u^2) * s 1 * s (k + 1)`. -/
theorem markovTrace_triple_conjLoop_sigmaRelator {z : R} {s : ℤ → R} (hs : s 0 = 1)
    (hz : (u : R) * (1 + (u : R) ^ 2) * z + 1 = 0) (k : ℤ) :
    (1 + (u : R) ^ 2) * markovTrace R u z s 3
        (((unitT (n := 2) u ^ k : (GeneralizedTypeB R u 3)ˣ) : GeneralizedTypeB R u 3) *
          conjLoop u ⟨1, by decide⟩ * conjLoop u (Fin.last 2) * sigmaRelator u ⟨0, by decide⟩) =
      s (k + 2) + ((1 + (u : R) ^ 2) * s 1 ^ 2 - s 2) * s k -
        (1 + (u : R) ^ 2) * s 1 * s (k + 1) := by
  have htr := isMarkovTraceTower_markovTrace u z s hs
  set V₀ : GeneralizedTypeB R u 2 := 1 + (u : R) • g (n := 2) u ⟨0, by decide⟩
  set a : GeneralizedTypeB R u 2 :=
    ((unitT (n := 1) u ^ k : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2) *
      conjLoop u (Fin.last 1)
  have ha_map : strandIncl R u 2 a *
      ((unitConjLoop u (Fin.last 2) ^ (1 : ℤ) : (GeneralizedTypeB R u 3)ˣ) :
        GeneralizedTypeB R u 3) =
      ((unitT (n := 2) u ^ k : (GeneralizedTypeB R u 3)ˣ) : GeneralizedTypeB R u 3) *
        conjLoop u ⟨1, by decide⟩ * conjLoop u (Fin.last 2) := by
    dsimp only [a]
    rw [map_mul, strandIncl_unitT_zpow, strandIncl_conjLoop, zpow_one, val_unitConjLoop]; rfl
  have hcomm_V0 : Commute (((unitConjLoop u (Fin.last 2) ^ (1 : ℤ) : (GeneralizedTypeB R u 3)ˣ) :
        GeneralizedTypeB R u 3)) (strandIncl R u 2 V₀) := by
    have hcg : Commute (unitConjLoop (R := R) u (Fin.last 2)) (unitG (n := 3) u ⟨0, by decide⟩) :=
      Units.ext <| by
        simp only [Units.val_mul, val_unitConjLoop, val_unitG]
        exact (commute_conjLoop_g_of_lt u ⟨0, by decide⟩ (Fin.last 2) (by decide)).eq
    have hc_el : Commute (conjLoop (R := R) u (Fin.last 2)) (g (n := 3) u ⟨0, by decide⟩) := by
      rw [commute_iff_eq, ← val_unitConjLoop, ← val_unitG u ⟨0, by decide⟩]
      simpa only [Units.val_mul] using congrArg Units.val hcg.eq
    dsimp only [V₀]
    rw [zpow_one, val_unitConjLoop, map_add, map_one, map_smul, strandIncl_g]
    exact (Commute.one_right _).add_right (hc_el.smul_right _)
  have htr2_tpow_g : ∀ r : ℤ, markovTrace R u z s 2
        (((unitT (n := 1) u ^ r : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2) *
          g (n := 2) u (Fin.last 0)) = z * s r := fun r ↦ by
    rw [← strandIncl_unitT_zpow u r, htr.map_mul_lastG]
    congr 1
    have h := htr.map_mul_conjLoop 0 1 r
    simpa only [map_one, one_mul, show (Fin.last 0 : Fin 1) = 0 from rfl, unitConjLoop_zero,
      htr.map_one, mul_one] using h
  have htr2_tp : ∀ r₁ r₂ : ℤ, markovTrace R u z s 2
        (((unitT (n := 1) u ^ r₁ : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2) *
          ((unitConjLoop u (Fin.last 1) ^ r₂ : (GeneralizedTypeB R u 2)ˣ) :
            GeneralizedTypeB R u 2)) = s r₁ * s r₂ := fun r₁ r₂ ↦ by
    rw [← strandIncl_unitT_zpow u r₁, htr.map_mul_conjLoop]
    have h := htr.map_mul_conjLoop 0 1 r₁
    simp only [map_one, one_mul, show (Fin.last 0 : Fin 1) = 0 from rfl, unitConjLoop_zero,
      htr.map_one, mul_one] at h
    rw [h]; ring
  have hpart1 : markovTrace R u z s 3
      (strandIncl R u 2 a * ↑(unitConjLoop u (Fin.last 2) ^ (1 : ℤ)) * strandIncl R u 2 V₀) =
      s 1 * (s k * s 1 + (u : R) * z * s (k + 1)) := by
    rw [mul_assoc (strandIncl R u 2 a), hcomm_V0.eq, ← mul_assoc, ← map_mul, htr.map_mul_conjLoop]
    congr 1
    dsimp only [a, V₀]
    rw [mul_add, mul_one, mul_smul_comm, map_add, map_smul, smul_eq_mul,
      ← val_unitConjLoop, ← zpow_one (unitConjLoop u (Fin.last 1)), htr2_tp k 1,
      mul_assoc _ _ (g u ⟨0, by decide⟩), show (⟨0, by decide⟩ : Fin 1) = Fin.last 0 from rfl,
      conjLoop_last_zpow_mul_g_last u 1,
      show (Fin.last 0 : Fin 1).castSucc = 0 from rfl, unitConjLoop_zero,
      ← mul_assoc _ (g (n := 2) u (Fin.last 0)),
      htr.mul_comm 2 (_ * _) (((unitT (n := 1) u ^ (1 : ℤ) :
        (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2)),
      ← mul_assoc, ← Units.val_mul, ← zpow_add, add_comm 1 k, htr2_tpow_g (k + 1)]; ring
  have hF1 : markovTrace R u z s 2 (t u * g (n := 2) u (Fin.last 0) *
        ((unitT (n := 1) u ^ k : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2) *
        conjLoop u (Fin.last 1)) =
      z * s (k + 2) + ((u : R) - ↑u⁻¹) * (s 1 * s (k + 1) - s 2 * s k) := by
    have hcomm := conjLoop_one_zpow_commutator_t (R := R) (n := 0) u 1
    simp only [zpow_one, val_unitConjLoop, val_unitT,
      show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl,
      show (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) = Fin.last 0 from rfl] at hcomm
    have htp_t : conjLoop (R := R) u (Fin.last 1) * t u =
        t u * conjLoop u (Fin.last 1) + ((u : R) - ↑u⁻¹) • (t u * g (n := 2) u (Fin.last 0) * t u -
            g (n := 2) u (Fin.last 0) *
              ((unitT (n := 1) u ^ (1 + 1 : ℤ) : (GeneralizedTypeB R u 2)ˣ) :
                GeneralizedTypeB R u 2)) := eq_add_of_sub_eq (by rw [← hcomm]; abel)
    rw [htr.mul_comm 2 (_ * _ * _) (conjLoop u (Fin.last 1)),
      ← mul_assoc (conjLoop u (Fin.last 1)) (t u * g (n := 2) u (Fin.last 0)),
      ← mul_assoc (conjLoop u (Fin.last 1)) (t u), htp_t, add_mul, add_mul,
      smul_mul_assoc, smul_mul_assoc, sub_mul, sub_mul, map_add, map_smul, smul_eq_mul, map_sub]
    have ht1 : markovTrace R u z s 2 (t u * conjLoop u (Fin.last 1) * g (n := 2) u (Fin.last 0) *
          ((unitT (n := 1) u ^ k : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2)) =
        z * s (k + 2) := by
      rw [mul_assoc (t u), ← val_unitConjLoop, ← zpow_one (unitConjLoop u (Fin.last 1)),
        conjLoop_last_zpow_mul_g_last u 1,
        show (Fin.last 0 : Fin 1).castSucc = 0 from rfl, unitConjLoop_zero, zpow_one, val_unitT,
        ← mul_assoc (t u) (g (n := 2) u (Fin.last 0)) (t u),
        mul_assoc (t u * g (n := 2) u (Fin.last 0)) (t u),
        htr.mul_comm 2 (t u * g (n := 2) u (Fin.last 0)),
        ← mul_assoc (t u * _) (t u),
        ← val_unitT, ← Units.val_mul (unitT u), ← zpow_one_add, ← Units.val_mul,
        ← zpow_add_one, show 1 + k + 1 = k + 2 by ring, htr2_tpow_g]
    have ht2 : markovTrace R u z s 2
        (t u * g (n := 2) u (Fin.last 0) * t u * g (n := 2) u (Fin.last 0) *
          ((unitT (n := 1) u ^ k : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2)) =
        s 1 * s (k + 1) + ((u : R) - ↑u⁻¹) * z * s (k + 2) := by
      have hmid : g (n := 2) u (Fin.last 0) * t u * g (n := 2) u (Fin.last 0) =
          conjLoop u (Fin.last 1) + ((u : R) - ↑u⁻¹) • (g (n := 2) u (Fin.last 0) * t u) := by
        have h := lastG_mul_strandIncl_conjLoop_mul_lastG (R := R) u 0 1
        rwa [zpow_one, zpow_one, val_unitConjLoop, val_unitConjLoop,
          strandIncl_conjLoop u (Fin.last 0),
          show (Fin.last 0 : Fin 1).castSucc = 0 from rfl, conjLoop_zero] at h
      rw [mul_assoc (t u) (g (n := 2) u (Fin.last 0)) (t u),
        mul_assoc (t u) (g (n := 2) u (Fin.last 0) * t u), hmid,
        htr.mul_comm 2 (_ * _)
          (((unitT (n := 1) u ^ k : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2)),
        ← mul_assoc, ← val_unitT,
        ← Units.val_mul, ← zpow_add_one, mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul,
        ← val_unitConjLoop, ← zpow_one (unitConjLoop u (Fin.last 1)), htr2_tp (k + 1) 1,
        ← mul_assoc _ (g (n := 2) u (Fin.last 0)),
        htr.mul_comm 2 (_ * _) (((unitT (n := 1) u : (GeneralizedTypeB R u 2)ˣ) :
          GeneralizedTypeB R u 2)),
        ← mul_assoc, ← Units.val_mul, ← zpow_one_add,
        show 1 + (k + 1) = k + 2 by ring, htr2_tpow_g]
      ring
    have ht3 : markovTrace R u z s 2
        (g (n := 2) u (Fin.last 0) *
          ((unitT (n := 1) u ^ (1 + 1 : ℤ) : (GeneralizedTypeB R u 2)ˣ) :
            GeneralizedTypeB R u 2) *
          g (n := 2) u (Fin.last 0) *
          ((unitT (n := 1) u ^ k : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2)) =
        s 2 * s k + ((u : R) - ↑u⁻¹) * z * s (k + 2) := by
      have hmid : g (n := 2) u (Fin.last 0) *
          ((unitT (n := 1) u ^ (2 : ℤ) : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2) *
          g (n := 2) u (Fin.last 0) =
          ((unitConjLoop u (Fin.last 1) ^ (2 : ℤ) : (GeneralizedTypeB R u 2)ˣ) :
            GeneralizedTypeB R u 2) + ((u : R) - ↑u⁻¹) •
              (g (n := 2) u (Fin.last 0) *
                ((unitT (n := 1) u ^ (2 : ℤ) : (GeneralizedTypeB R u 2)ˣ) :
                  GeneralizedTypeB R u 2)) := by
        have h := lastG_mul_strandIncl_conjLoop_mul_lastG (R := R) u 0 2
        rwa [strandIncl_unitConjLoop_zpow,
          show (Fin.last 0 : Fin 1).castSucc = 0 from rfl, unitConjLoop_zero] at h
      rw [show (1 + 1 : ℤ) = 2 by norm_num, hmid,
        htr.mul_comm 2 _
          (((unitT (n := 1) u ^ k : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2)),
        mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul,
        htr2_tp k 2, ← mul_assoc _ (g (n := 2) u (Fin.last 0)), htr.mul_comm 2 (_ * _),
        ← mul_assoc, ← Units.val_mul, ← zpow_add, add_comm 2 k, htr2_tpow_g]
      ring
    rw [ht1, ht2, ht3]
    ring
  have hpart2 : markovTrace R u z s 3
      (strandIncl R u 2 a * ↑(unitConjLoop u (Fin.last 2) ^ (1 : ℤ)) *
        (strandIncl R u 2 V₀ * g (n := 3) u (Fin.last 1) * strandIncl R u 2 V₀)) =
      z * ((u : R) ^ 2 * s 1 * s (k + 1) + s 2 * s k +
        (u : R) * (1 + (u : R) ^ 2) * z * s (k + 2)) := by
    have hassoc : strandIncl R u 2 a * ↑(unitConjLoop u (Fin.last 2) ^ (1 : ℤ)) *
        (strandIncl R u 2 V₀ * g (n := 3) u (Fin.last 1) * strandIncl R u 2 V₀) =
        strandIncl R u 2 (a * V₀) * g (n := 3) u (Fin.last 1) *
          strandIncl R u 2 (↑(unitConjLoop u (Fin.last 1) ^ (1 : ℤ)) * V₀) := by
      calc _ = strandIncl R u 2 a *
                (↑(unitConjLoop u (Fin.last 2) ^ (1 : ℤ)) * strandIncl R u 2 V₀) *
                g (n := 3) u (Fin.last 1) * strandIncl R u 2 V₀ := by simp only [mul_assoc]
        _ = strandIncl R u 2 (a * V₀) *
              (↑(unitConjLoop u (Fin.last 2) ^ (1 : ℤ)) * g (n := 3) u (Fin.last 1)) *
              strandIncl R u 2 V₀ := by
            rw [hcomm_V0.eq, ← mul_assoc (strandIncl R u 2 a), ← map_mul]
            simp only [mul_assoc]
        _ = strandIncl R u 2 (a * V₀) * (g (n := 3) u (Fin.last 1) *
                (strandIncl R u 2 ↑(unitConjLoop u (Fin.last 1) ^ (1 : ℤ)) *
                  strandIncl R u 2 V₀)) := by
            rw [conjLoop_last_zpow_mul_g_last u 1, ← strandIncl_unitConjLoop_zpow u (Fin.last 1) 1]
            simp only [mul_assoc]
        _ = _ := by rw [← map_mul, ← mul_assoc]
    rw [hassoc, htr.mul_comm 3 (_ * _), ← mul_assoc, ← map_mul, htr.map_mul_lastG]
    have hrot : markovTrace R u z s 2 (↑(unitConjLoop u (Fin.last 1) ^ (1 : ℤ)) * V₀ * (a * V₀)) =
        markovTrace R u z s 2 (a * (V₀ * ↑(unitConjLoop u (Fin.last 0).succ ^ (1 : ℤ)) * V₀)) := by
      rw [show (Fin.last 1 : Fin 2) = (Fin.last 0).succ from rfl]
      calc markovTrace R u z s 2 (↑(unitConjLoop u (Fin.last 0).succ ^ (1 : ℤ)) * V₀ * (a * V₀))
          = markovTrace R u z s 2
              ((↑(unitConjLoop u (Fin.last 0).succ ^ (1 : ℤ)) * V₀ * a) * V₀) := by
            simp only [mul_assoc]
        _ = markovTrace R u z s 2
              (V₀ * (↑(unitConjLoop u (Fin.last 0).succ ^ (1 : ℤ)) * V₀ * a)) :=
            htr.mul_comm 2 _ V₀
        _ = markovTrace R u z s 2
              ((V₀ * ↑(unitConjLoop u (Fin.last 0).succ ^ (1 : ℤ)) * V₀) * a) := by
            simp only [mul_assoc]
        _ = _ := htr.mul_comm 2 _ a
    rw [hrot, V0_mul_conjLoop_one_zpow_mul_V0 u 1, zpow_one, val_unitT]
    congr 1
    dsimp only [a, V₀]
    set g₀ := g (R := R) (n := 2) u (Fin.last 0)
    set tk_el := ((unitT (n := 1) u ^ k : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2)
    set tp_el := conjLoop (R := R) u (Fin.last 1)
    change markovTrace R u z s 2
      ((tk_el * tp_el) * ((1 + (u : R) • g₀) * t u * (1 + (u : R) • g₀))) = _
    have hexp : (tk_el * tp_el) * ((1 + (u : R) • g₀) * t u * (1 + (u : R) • g₀)) =
        (tk_el * tp_el * t u) + (u : R) • (tk_el * (tp_el * g₀) * t u) +
          (u : R) • (tk_el * tp_el * (t u * g₀)) +
          ((u : R) ^ 2) • (tk_el * (tp_el * g₀) * t u * g₀) := by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
        smul_smul, pow_two, mul_assoc]
      abel
    have htp_g0 : tp_el * g₀ = g₀ * t u := by
      dsimp only [tp_el, g₀]
      have h := conjLoop_last_zpow_mul_g_last (R := R) (n := 0) u 1
      simpa only [zpow_one, val_unitConjLoop,
        show (Fin.last 0 : Fin 1).castSucc = 0 from rfl, conjLoop_zero] using h
    have he1 : markovTrace R u z s 2 (tk_el * tp_el * t u) = s (k + 1) * s 1 := by
      rw [htr.mul_comm 2 (tk_el * tp_el) (t u), ← mul_assoc]
      dsimp only [tk_el, tp_el]
      rw [← val_unitT, ← Units.val_mul, ← zpow_one_add, add_comm 1 k,
        ← val_unitConjLoop, ← zpow_one (unitConjLoop u (Fin.last 1)), htr2_tp (k + 1) 1]
    have he2' : markovTrace R u z s 2 (tk_el * (tp_el * g₀) * t u) = z * s (k + 2) := by
      have ht2k : t (R := R) (n := 1) u * t u * tk_el =
          ((unitT (n := 1) u ^ (k + 2) : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2) := by
        dsimp only [tk_el]
        rw [mul_assoc, ← val_unitT, ← Units.val_mul, ← zpow_one_add, ← Units.val_mul,
          ← zpow_one_add, show (1 : ℤ) + (1 + k) = k + 2 by ring]
      rw [htp_g0, show tk_el * (g₀ * t u) * t u = (tk_el * g₀) * (t u * t u) by
          simp only [mul_assoc], htr.mul_comm 2 (tk_el * g₀) (t u * t u), ← mul_assoc,
        ht2k, htr2_tpow_g]
    have he3' : markovTrace R u z s 2 (tk_el * tp_el * (t u * g₀)) =
        z * s (k + 2) + ((u : R) - ↑u⁻¹) * (s 1 * s (k + 1) - s 2 * s k) := by
      rw [htr.mul_comm 2 (tk_el * tp_el) (t u * g₀), ← mul_assoc]
      exact hF1
    have he4' : markovTrace R u z s 2 (tk_el * (tp_el * g₀) * t u * g₀) =
        s k * s 2 + ((u : R) - ↑u⁻¹) * z * s (k + 2) := by
      have hmid : g₀ * ((unitT (n := 1) u ^ (2 : ℤ) : (GeneralizedTypeB R u 2)ˣ) :
            GeneralizedTypeB R u 2) * g₀ =
          ((unitConjLoop u (Fin.last 1) ^ (2 : ℤ) : (GeneralizedTypeB R u 2)ˣ) :
            GeneralizedTypeB R u 2) + ((u : R) - ↑u⁻¹) •
              (g₀ * ((unitT (n := 1) u ^ (2 : ℤ) : (GeneralizedTypeB R u 2)ˣ) :
                GeneralizedTypeB R u 2)) := by
        have h := lastG_mul_strandIncl_conjLoop_mul_lastG (R := R) u 0 2
        rwa [strandIncl_unitConjLoop_zpow,
          show (Fin.last 0 : Fin 1).castSucc = 0 from rfl, unitConjLoop_zero] at h
      have ht2_eq : t (R := R) (n := 1) u * t u =
          ((unitT (n := 1) u ^ (2 : ℤ) : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2) := by
        rw [← val_unitT, ← Units.val_mul, ← zpow_two]
      have hassoc4 : tk_el * (tp_el * g₀) * t u * g₀ =
          tk_el * (g₀ * ((unitT (n := 1) u ^ (2 : ℤ) : (GeneralizedTypeB R u 2)ˣ) :
            GeneralizedTypeB R u 2) * g₀) := by
        rw [htp_g0]
        calc tk_el * (g₀ * t u) * t u * g₀
            = tk_el * (g₀ * (t u * t u) * g₀) := by simp only [mul_assoc]
          _ = _ := by rw [ht2_eq]
      rw [hassoc4, hmid, mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul,
        htr2_tp k 2, ← mul_assoc tk_el, htr.mul_comm 2 (tk_el * _), ← mul_assoc,
        show ((unitT (n := 1) u ^ (2 : ℤ) : (GeneralizedTypeB R u 2)ˣ) :
            GeneralizedTypeB R u 2) * tk_el =
          ((unitT (n := 1) u ^ (k + 2) : (GeneralizedTypeB R u 2)ˣ) : GeneralizedTypeB R u 2) by
          dsimp only [tk_el]; rw [← Units.val_mul, ← zpow_add, add_comm 2 k], htr2_tpow_g]
      ring
    rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, he1, he2', he3', he4']
    have hu : (u : R) * ↑u⁻¹ = 1 := Units.mul_inv u
    linear_combination (s 1 * s (k + 1) - s 2 * s k + (u : R) * z * s (k + 2)) * (-hu)
  rw [← ha_map, sigmaRelator_zero_eq_V0, mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul]
  change (1 + (u : R) ^ 2) * (markovTrace R u z s 3
          (strandIncl R u 2 a * ↑(unitConjLoop u (Fin.last 2) ^ (1 : ℤ)) * strandIncl R u 2 V₀) +
        (u : R) * markovTrace R u z s 3
          (strandIncl R u 2 a * ↑(unitConjLoop u (Fin.last 2) ^ (1 : ℤ)) *
            (strandIncl R u 2 V₀ * g (n := 3) u (Fin.last 1) * strandIncl R u 2 V₀))) = _
  rw [hpart1, hpart2]
  linear_combination ((1 + (u : R) ^ 2) * s 1 * s (k + 1) + s 2 * s k +
      ((u : R) * (1 + (u : R) ^ 2) * z - 1) * s (k + 2)) * hz

private lemma markovTrace_kill_loopQuad {z : R} {s : ℤ → R} (hs : s 0 = 1)
    (hloop : IsKauffmanLoopSeq u s) :
    let α : R := (1 + (u : R) ^ 2) * s 1
    let β : R := (1 + (u : R) ^ 2) * s 1 ^ 2 - s 2
    IsUnit β ∧
    ∀ (m : ℕ) (j : Fin (m + 1)) (x y : GeneralizedTypeB R u (m + 1)), markovTrace R u z s (m + 1)
        (x * (conjLoop u j * conjLoop u j - α • conjLoop u j + algebraMap R _ β) * y) = 0 := by
  have htr := isMarkovTraceTower_markovTrace u z s hs
  intro α β
  have hβ_unit : IsUnit β := by
    have hk0 := hloop 0
    rw [zero_add, zero_sub, hs, mul_one] at hk0
    have hβ_sm1 : β * s (-1) = (u : R) ^ 2 * s 1 := by linear_combination hk0
    have hkm1 := hloop (-1)
    rw [neg_add_cancel, show (-1 : ℤ) - 1 = -2 by norm_num, hs] at hkm1
    have hinv : β * ((1 + (↑u⁻¹ : R) ^ 2) * s (-1) ^ 2 - s (-2)) = 1 := by
      have hu2 : (u : R) ^ 2 * (↑u⁻¹ : R) ^ 2 = 1 := by
        rw [← mul_pow, Units.mul_inv, one_pow]
      have step1 : β * ((1 + (↑u⁻¹ : R) ^ 2) * s (-1) ^ 2 - s (-2)) =
          (1 + (u : R) ^ 2) * ((↑u⁻¹ : R) ^ 2 * (β * s (-1))) * s (-1) - β * s (-2) := by
        linear_combination -β * s (-1) ^ 2 * hu2
      rw [step1, hβ_sm1]
      linear_combination (1 + (u : R) ^ 2) * s 1 * s (-1) * hu2 - hkm1
    exact (Units.mkOfMulEqOne β _ hinv).isUnit
  refine ⟨hβ_unit, ?_⟩
  have hQ0_stage : ∀ (m : ℕ) (w : GeneralizedTypeB R u (m + 1)), markovTrace R u z s (m + 1)
        ((t u * t u - α • t u + algebraMap R _ β) * w) = 0 := by
    intro m
    induction m with
    | zero =>
      intro w
      obtain ⟨vw, rfl⟩ := (conjLoopCosetEquiv R u 0).surjective w
      induction vw using Finsupp.induction_linear with
      | zero => simp
      | add v₁ v₂ h₁ h₂ => rw [map_add, mul_add, map_add, h₁, h₂, add_zero]
      | single p c =>
        rcases p with ⟨k, j⟩
        have hj : j = Fin.last 0 := Fin.eq_zero j; subst hj
        simp only [conjLoopCosetEquiv_single, Fin.val_last, cosetRep_self, mul_one]
        have h1 : ∀ r : ℤ, markovTrace R u z s 1
              (((unitT (n := 0) u ^ r : (GeneralizedTypeB R u 1)ˣ) : GeneralizedTypeB R u 1) *
                (strandIncl R u 0 c * ↑(unitConjLoop u (Fin.last 0) ^ k))) =
              s (k + r) * markovTrace R u z s 0 c := fun r ↦ by
          rw [mul_comm_stage_one u
              (((unitT (n := 0) u ^ r : (GeneralizedTypeB R u 1)ˣ) : GeneralizedTypeB R u 1)),
            mul_assoc, show (Fin.last 0 : Fin 1) = 0 from rfl, unitConjLoop_zero, ← Units.val_mul,
            ← zpow_add, ← unitConjLoop_zero (n := 0) u, show (0 : Fin 1) = Fin.last 0 from rfl,
            htr.map_mul_conjLoop]
        have ht2 : t (R := R) (n := 0) u * t u =
            ((unitT (n := 0) u ^ (2 : ℤ) : (GeneralizedTypeB R u 1)ˣ) :
              GeneralizedTypeB R u 1) := by
          rw [← val_unitT, ← Units.val_mul, ← zpow_two]
        have ht1 : t (R := R) (n := 0) u =
            ((unitT (n := 0) u ^ (1 : ℤ) : (GeneralizedTypeB R u 1)ˣ) : GeneralizedTypeB R u 1) :=
          by simp
        have ht0 : (algebraMap R (GeneralizedTypeB R u 1) β) =
            β • ((unitT (n := 0) u ^ (0 : ℤ) : (GeneralizedTypeB R u 1)ˣ) :
              GeneralizedTypeB R u 1) := by
          simp [Algebra.algebraMap_eq_smul_one]
        rw [ht2, ht1, ht0, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc,
          map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          h1 2, h1 1, h1 0, add_zero]
        have hk1 := hloop (k + 1)
        rw [show k + 1 + 1 = k + 2 by ring, show k + 1 - 1 = k by ring] at hk1
        dsimp only [α, β]
        linear_combination markovTrace R u z s 0 c * hk1
    | succ d ih =>
      set Qd : GeneralizedTypeB R u (d + 1) := t u * t u - α • t u + algebraMap R _ β
      have hQd_map : strandIncl R u (d + 1) Qd =
          (t u * t u - α • t u + algebraMap R _ β : GeneralizedTypeB R u (d + 2)) := by
        simp [Qd]
      intro w
      rw [← hQd_map]
      refine LinearMap.congr_fun (stage_linearMap_ext u
        (F := markovTrace R u z s (d + 2) ∘ₗ LinearMap.mulLeft R (strandIncl R u (d + 1) Qd))
        (G := 0) (fun a k ↦ ?_) (fun a b ↦ ?_)) w
      · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply]
        rw [← mul_assoc, ← map_mul, htr.map_mul_conjLoop, ih a, mul_zero]
      · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply]
        rw [← mul_assoc (strandIncl R u (d + 1) Qd), ← mul_assoc (strandIncl R u (d + 1) Qd),
          ← map_mul, markovTrace_incl_mul_lastG_mul_incl u hs,
          htr.mul_comm (d + 1) b (Qd * a), mul_assoc Qd a b, ih (a * b), mul_zero]
  intro m j x y
  have hconj_j : ∃ C : (GeneralizedTypeB R u (m + 1))ˣ,
      conjByUnit (R := R) C (t u) = conjLoop u j := by
    obtain ⟨jval, hj⟩ := j
    induction jval with
    | zero =>
      refine ⟨1, ?_⟩
      change conjByUnit (R := R) 1 (t u) = conjLoop u (0 : Fin (m + 1))
      simp [conjByUnit_apply]
    | succ r ihr =>
      obtain ⟨C₀, hC₀⟩ := ihr (by omega)
      set gr : (GeneralizedTypeB R u (m + 1))ˣ := unitG (n := m + 1) u ⟨r, by omega⟩
      refine ⟨gr * C₀, ?_⟩
      calc conjByUnit (R := R) (gr * C₀) (t u)
          = conjByUnit (R := R) gr (conjByUnit (R := R) C₀ (t u)) := by
            simp [conjByUnit_apply, mul_inv_rev, mul_assoc]
        _ = conjByUnit (R := R) gr (conjLoop u ⟨r, by omega⟩) := by rw [hC₀]
        _ = conjLoop u ⟨r + 1, hj⟩ := by
            rw [conjByUnit_apply, val_unitG]
            exact (conjLoop_succ u (⟨r, by omega⟩ : Fin m)).symm
  obtain ⟨C, hC⟩ := hconj_j
  have hQ_conj : conjByUnit (R := R) C (t u * t u - α • t u + algebraMap R _ β) =
      conjLoop u j * conjLoop u j - α • conjLoop u j + algebraMap R _ β := by
    simp [map_add, map_sub, map_mul, map_smul, AlgHom.commutes, hC]
  calc markovTrace R u z s (m + 1)
          (x * (conjLoop u j * conjLoop u j - α • conjLoop u j + algebraMap R _ β) * y)
      = markovTrace R u z s (m + 1) ((x * ((C : GeneralizedTypeB R u (m + 1)) *
            (t u * t u - α • t u + algebraMap R _ β)) * ↑C⁻¹) * y) := by
        rw [← hQ_conj, conjByUnit_apply]; simp only [mul_assoc]
    _ = markovTrace R u z s (m + 1) ((y * x * (C : GeneralizedTypeB R u (m + 1))) *
            ((t u * t u - α • t u + algebraMap R _ β) * ↑C⁻¹)) := by
        rw [htr.mul_comm (m + 1) _ y]; simp only [mul_assoc]
    _ = markovTrace R u z s (m + 1) ((t u * t u - α • t u + algebraMap R _ β) *
            (↑C⁻¹ * (y * x * (C : GeneralizedTypeB R u (m + 1))))) := by
        rw [htr.mul_comm (m + 1) (y * x * C)]; simp only [mul_assoc]
    _ = 0 := hQ0_stage m _

/-- When `u * (1 + u^2) * z + 1 = 0` and `s` (`s 0 = 1`) is a Kauffman-bracket loop sequence for
`u`, `markovTrace R u z s n` vanishes on `sigmaIdeal R u n` for every `n : ℕ`. -/
theorem markovTrace_eq_zero_of_mem_sigmaIdeal {z : R} {s : ℤ → R} (hs : s 0 = 1)
    (hz : (u : R) * (1 + (u : R) ^ 2) * z + 1 = 0) (hloop : IsKauffmanLoopSeq u s)
    {n : ℕ} {x : GeneralizedTypeB R u n} (hx : x ∈ sigmaIdeal R u n) :
    markovTrace R u z s n x = 0 := by
  have htr := isMarkovTraceTower_markovTrace u z s hs
  suffices hall : ∀ (m : ℕ) (i : Fin (m - 2)) (a : GeneralizedTypeB R u m),
      markovTrace R u z s m (a * sigmaRelator u i) = 0 by
    let J : TwoSidedIdeal (GeneralizedTypeB R u n) := TwoSidedIdeal.mk'
        {y | ∀ a : GeneralizedTypeB R u n, markovTrace R u z s n (a * y) = 0} (fun a ↦ by simp)
        (fun {y₁ y₂} h₁ h₂ a ↦ by rw [mul_add, map_add, h₁ a, h₂ a, add_zero])
        (fun {y₁} h₁ a ↦ by rw [mul_neg, map_neg, h₁ a, neg_zero])
        (fun {b y₁} hy₁ a ↦ by rw [← mul_assoc]; exact hy₁ (a * b)) (fun {y₁ b} hy₁ a ↦ by
          rw [← mul_assoc, htr.mul_comm n (a * y₁) b, ← mul_assoc]
          exact hy₁ (b * a))
    have hle : sigmaIdeal R u n ≤ J := by
      rw [sigmaIdeal, TwoSidedIdeal.span_le]; rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
      exact hall n i
    have hxJ : ∀ a, markovTrace R u z s n (a * x) = 0 := by
      have hmem := hle hx; rwa [TwoSidedIdeal.mem_mk'] at hmem
    simpa only [one_mul] using hxJ 1
  have hbase3 : ∀ a : GeneralizedTypeB R u 3,
      markovTrace R u z s 3 (a * sigmaRelator u ⟨0, by decide⟩) = 0 := by
    set R₀ : GeneralizedTypeB R u 3 := sigmaRelator u ⟨0, by decide⟩
    obtain ⟨hβ_unit, hkillQ⟩ := markovTrace_kill_loopQuad (z := z) u hs hloop
    set α : R := (1 + (u : R) ^ 2) * s 1
    set β : R := (1 + (u : R) ^ 2) * s 1 ^ 2 - s 2
    obtain ⟨βu, hβu⟩ := hβ_unit
    let K : Submodule R (GeneralizedTypeB R u 3) :=
      { carrier := {a | markovTrace R u z s 3 (a * R₀) = 0}
        zero_mem' := by simp
        add_mem' := fun {a₁ a₂} h₁ h₂ ↦ by
          change markovTrace R u z s 3 _ = 0 at h₁ h₂ ⊢
          rw [add_mul, map_add, h₁, h₂, add_zero]
        smul_mem' := fun r {a₁} h₁ ↦ by
          change markovTrace R u z s 3 _ = 0 at h₁ ⊢
          rw [smul_mul_assoc, map_smul, h₁, smul_zero] }
    have hK_mul_typeA : ∀ (h : TauCeti.TypeAHeckeAlgebra R u 3) {a : GeneralizedTypeB R u 3},
        a ∈ K → a * typeAHom R u 3 h ∈ K := by
      intro h
      obtain ⟨p, rfl⟩ := TauCeti.TypeAHeckeAlgebra.mkAlgHom_surjective (R := R) (q := u) (n := 3) h
      induction p using FreeAlgebra.induction with
      | grade0 r =>
        intro a ha
        rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
        exact K.smul_mem r ha
      | grade1 j =>
        intro a ha
        rw [TauCeti.TypeAHeckeAlgebra.mkAlgHom_ι, typeAHom_T]
        have heig := g_mul_sigmaRelator (R := R) (n := 3) u ⟨0, by decide⟩
        fin_cases j
        · change markovTrace R u z s 3 ((a * g u ⟨0, by decide⟩) * R₀) = 0
          rw [mul_assoc, heig.1, mul_smul_comm, map_smul, ha, smul_zero]
        · change markovTrace R u z s 3 ((a * g u ⟨1, by decide⟩) * R₀) = 0
          rw [mul_assoc, heig.2.2.1, mul_smul_comm, map_smul, ha, smul_zero]
      | add p₁ p₂ h₁ h₂ =>
        intro a ha
        rw [map_add, map_add, mul_add]
        exact K.add_mem (h₁ ha) (h₂ ha)
      | mul p₁ p₂ h₁ h₂ =>
        intro a ha
        rw [map_mul, map_mul, ← mul_assoc]
        exact h₂ (h₁ ha)
    have hzpow_span : ∀ (j : Fin 3) (x y : GeneralizedTypeB R u 3),
        markovTrace R u z s 3 (x * y * R₀) = 0 →
        markovTrace R u z s 3 (x * conjLoop u j * y * R₀) = 0 → ∀ k : ℤ, markovTrace R u z s 3
          (x * ((unitConjLoop u j ^ k : (GeneralizedTypeB R u 3)ˣ) : GeneralizedTypeB R u 3) *
            y * R₀) = 0 := by
      intro j x y h0 h1
      let L : ℤ → R := fun k ↦ markovTrace R u z s 3
          (x * ((unitConjLoop u j ^ k : (GeneralizedTypeB R u 3)ˣ) : GeneralizedTypeB R u 3) *
            y * R₀)
      have hL0 : L 0 = 0 := by simpa only [L, zpow_zero, Units.val_one, mul_one] using h0
      have hL1 : L 1 = 0 := by simpa only [L, zpow_one, val_unitConjLoop] using h1
      have hrec : ∀ k : ℤ, L (k + 2) - α * L (k + 1) + β * L k = 0 := fun k ↦ by
        have hq := hkillQ 2 j
          (x * ((unitConjLoop u j ^ k : (GeneralizedTypeB R u 3)ˣ) : GeneralizedTypeB R u 3))
          (y * R₀)
        have hprod : x * ↑(unitConjLoop u j ^ k) *
            (conjLoop u j * conjLoop u j - α • conjLoop u j + algebraMap R _ β) * (y * R₀) =
            (x * ↑(unitConjLoop u j ^ (k + 2)) * y * R₀) -
              α • (x * ↑(unitConjLoop u j ^ (k + 1)) * y * R₀) +
              β • (x * ↑(unitConjLoop u j ^ k) * y * R₀) := by
          have hp2 : ((unitConjLoop u j ^ k : (GeneralizedTypeB R u 3)ˣ) :
                GeneralizedTypeB R u 3) * (conjLoop u j * conjLoop u j) =
              ↑(unitConjLoop u j ^ (k + 2)) := by
            rw [← val_unitConjLoop, ← Units.val_mul, ← Units.val_mul, ← mul_assoc,
              ← zpow_add_one, ← zpow_add_one, show k + 1 + 1 = k + 2 by ring]
          have hp1 : ((unitConjLoop u j ^ k : (GeneralizedTypeB R u 3)ˣ) :
                GeneralizedTypeB R u 3) * conjLoop u j = ↑(unitConjLoop u j ^ (k + 1)) := by
            rw [← val_unitConjLoop, ← Units.val_mul, ← zpow_add_one]
          rw [mul_add, mul_sub, mul_smul_comm, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
            mul_one, mul_assoc x _ (conjLoop u j * conjLoop u j), hp2,
            mul_assoc x _ (conjLoop u j), hp1, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc]
          simp only [mul_assoc]
        rw [hprod, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hq
        exact hq
      have hpos : ∀ n : ℕ, L (n : ℤ) = 0 ∧ L ((n : ℤ) + 1) = 0 := by
        intro n
        induction n with
        | zero => exact ⟨hL0, by simpa using hL1⟩
        | succ n ih =>
          refine ⟨by simpa [Nat.cast_succ] using ih.2, ?_⟩
          have hr := hrec (n : ℤ)
          rw [ih.1, ih.2, mul_zero, mul_zero, sub_zero, add_zero] at hr
          simpa [Nat.cast_succ, add_assoc, one_add_one_eq_two] using hr
      have hneg : ∀ n : ℕ, L (-(n : ℤ)) = 0 ∧ L (-(n : ℤ) + 1) = 0 := by
        intro n
        induction n with
        | zero => simpa using ⟨hL0, hL1⟩
        | succ n ih =>
          have hsecond : L (-((n + 1 : ℕ) : ℤ) + 1) = 0 := by
            simpa [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring] using ih.1
          refine ⟨?_, hsecond⟩
          have hr := hrec (-((n + 1 : ℕ) : ℤ))
          rw [hsecond, show -((n + 1 : ℕ) : ℤ) + 2 = -(n : ℤ) + 1 by push_cast; ring, ih.2,
            mul_zero, sub_zero, zero_add] at hr
          have hmul := congrArg (fun r : R ↦ (↑βu⁻¹ : R) * r) hr
          simpa only [mul_zero, ← mul_assoc, ← hβu, Units.inv_mul, one_mul] using hmul
      intro k
      rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
      · exact (hpos n).1
      · exact (hneg n).1
    have hincl_zero : ∀ b : GeneralizedTypeB R u 2,
        markovTrace R u z s 3 (strandIncl R u 2 b * R₀) = 0 := fun b ↦ by
      set V₀ : GeneralizedTypeB R u 2 := 1 + (u : R) • g (n := 2) u ⟨0, by decide⟩
      have hV0_sq : V₀ * V₀ = (1 + (u : R) ^ 2) • V₀ := by
        change (1 + (u : R) • g u ⟨0, by decide⟩) * V₀ = (1 + (u : R) ^ 2) • V₀
        rw [add_mul, one_mul, smul_mul_assoc, g_mul_V0, smul_smul, pow_two, add_smul, one_smul]
      rw [show R₀ = sigmaRelator u ⟨0, by decide⟩ from rfl, sigmaRelator_zero_eq_V0]
      change markovTrace R u z s 3
        (strandIncl R u 2 b * (strandIncl R u 2 V₀ +
          (u : R) • (strandIncl R u 2 V₀ * g (n := 3) u (Fin.last 1) * strandIncl R u 2 V₀))) = 0
      rw [mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul, ← map_mul, htr.map_strandIncl,
        ← mul_assoc (strandIncl R u 2 b) (strandIncl R u 2 V₀ * g (n := 3) u (Fin.last 1)),
        ← mul_assoc (strandIncl R u 2 b) (strandIncl R u 2 V₀), ← map_mul,
        markovTrace_incl_mul_lastG_mul_incl u hs,
        htr.mul_comm 2 V₀ (b * V₀), mul_assoc b V₀ V₀, hV0_sq, mul_smul_comm, map_smul,
        smul_eq_mul]
      linear_combination markovTrace R u z s 2 (b * V₀) * hz
    have hmon8 : ∀ e₀ e₁ e₂ : ℤ, (e₀ = 0 ∨ e₀ = 1) → (e₁ = 0 ∨ e₁ = 1) → (e₂ = 0 ∨ e₂ = 1) →
        markovTrace R u z s 3 ((((unitConjLoop u (0 : Fin 3) ^ e₀ : (GeneralizedTypeB R u 3)ˣ) :
              GeneralizedTypeB R u 3) *
            ((unitConjLoop u (1 : Fin 3) ^ e₁ : (GeneralizedTypeB R u 3)ˣ) :
              GeneralizedTypeB R u 3) *
            ((unitConjLoop u (Fin.last 2) ^ e₂ : (GeneralizedTypeB R u 3)ˣ) :
              GeneralizedTypeB R u 3)) * R₀) = 0 := by
      rintro e₀ e₁ e₂ (rfl | rfl) (rfl | rfl) (rfl | rfl)
      · simpa using hincl_zero 1
      · dsimp only [R₀]
        have h := markovTrace_t_zpow_conjLoop_two_sigmaRelator (z := z) u hs 0 1
        rw [hz, zero_mul] at h
        simpa using h
      · simp only [zpow_zero, zpow_one, Units.val_one, one_mul, mul_one, val_unitConjLoop]
        rw [show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
          ← strandIncl_conjLoop u (Fin.last 1)]
        exact hincl_zero _
      · simp only [zpow_zero, zpow_one, Units.val_one, one_mul, val_unitConjLoop]
        set g₀ : (GeneralizedTypeB R u 3)ˣ := unitG (n := 3) u ⟨0, by decide⟩
        set g₁ : (GeneralizedTypeB R u 3)ˣ := unitG (n := 3) u (Fin.last 1)
        set C : (GeneralizedTypeB R u 3)ˣ := g₀ * g₁
        have hu_Ct : C * unitT (n := 2) u * C⁻¹ = unitConjLoop u (1 : Fin 3) := by
          have hc : g₁ * unitT (n := 2) u * g₁⁻¹ = unitT (n := 2) u := by
            have hcomm : Commute g₁ (unitT (n := 2) u) := Units.ext <| by
                simp only [g₁, Units.val_mul, val_unitG, val_unitT]
                exact (commute_t_g (R := R) (u := u) (i := Fin.last 1) (by decide)).symm.eq
            rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
          calc C * unitT (n := 2) u * C⁻¹ = g₀ * (g₁ * unitT (n := 2) u * g₁⁻¹) * g₀⁻¹ := by
                dsimp only [C]; simp only [mul_inv_rev, mul_assoc]
            _ = g₀ * unitT (n := 2) u * g₀⁻¹ := by rw [hc]
            _ = unitConjLoop u (1 : Fin 3) := by
                rw [← unitConjLoop_zero (n := 2) u]
                exact (unitConjLoop_succ u (⟨0, by decide⟩ : Fin 2)).symm
        have hCt : conjByUnit (R := R) C (t u) = conjLoop u (1 : Fin 3) := by
          rw [conjByUnit_apply, ← val_unitT, ← val_unitConjLoop]
          simpa only [Units.val_mul] using congrArg Units.val hu_Ct
        have hCtp1 : conjByUnit (R := R) C (conjLoop u (1 : Fin 3)) = conjLoop u (Fin.last 2) := by
          have hbr : g₀ * g₁ * g₀ = g₁ * g₀ * g₁ := Units.ext <| by
              simp only [g₀, g₁, Units.val_mul, val_unitG]
              exact g_braid (u := u) (n := 3) (Or.inl rfl)
          have hCg0 : C * g₀ * C⁻¹ = g₁ := by
            dsimp only [C]
            rw [mul_inv_rev, mul_assoc g₀ g₁ g₀, ← mul_assoc g₀ g₁ g₀, hbr]
            simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
          have hstep : conjLoop (R := R) u (1 : Fin 3) = conjByUnit (R := R) g₀ (t u) := by
            rw [conjByUnit_apply, val_unitG, ← conjLoop_zero (n := 2) u]
            exact conjLoop_succ u (⟨0, by decide⟩ : Fin 2)
          rw [hstep, conjByUnit_apply, conjByUnit_apply]
          have hu : C * (g₀ * unitT (n := 2) u * g₀⁻¹) * C⁻¹ = unitConjLoop u (Fin.last 2) := by
            calc C * (g₀ * unitT (n := 2) u * g₀⁻¹) * C⁻¹
                = (C * g₀ * C⁻¹) * (C * unitT (n := 2) u * C⁻¹) * (C * g₀ * C⁻¹)⁻¹ := by
                  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
              _ = g₁ * unitConjLoop u (1 : Fin 3) * g₁⁻¹ := by rw [hCg0, hu_Ct]
              _ = unitConjLoop u (Fin.last 2) := (unitConjLoop_succ u (Fin.last 1)).symm
          simpa only [Units.val_mul, val_unitT, val_unitConjLoop] using congrArg Units.val hu
        have heig := g_mul_sigmaRelator (R := R) (n := 3) u ⟨0, by decide⟩
        have hCR0 : (↑C⁻¹ : GeneralizedTypeB R u 3) * R₀ * C = R₀ := by
          have hR_C : R₀ * (C : GeneralizedTypeB R u 3) = ((u : R) ^ 2) • R₀ := by
            dsimp only [C, g₀, g₁, R₀]
            rw [Units.val_mul, val_unitG, val_unitG, ← mul_assoc, heig.2.1, smul_mul_assoc,
              show (Fin.last 1 : Fin 2) = ⟨1, by decide⟩ from rfl, heig.2.2.2, smul_smul, pow_two]
          have hC_R : (C : GeneralizedTypeB R u 3) * R₀ = ((u : R) ^ 2) • R₀ := by
            dsimp only [C, g₀, g₁, R₀]
            rw [Units.val_mul, val_unitG, val_unitG, mul_assoc,
              show (Fin.last 1 : Fin 2) = ⟨1, by decide⟩ from rfl, heig.2.2.1, mul_smul_comm,
              heig.1, smul_smul, pow_two]
          rw [mul_assoc, hR_C, ← hC_R, ← mul_assoc, Units.inv_mul, one_mul]
        have hprod_C : conjLoop (R := R) u (1 : Fin 3) * conjLoop u (Fin.last 2) =
            (C : GeneralizedTypeB R u 3) * (t u * conjLoop u (1 : Fin 3)) *
              (↑C⁻¹ : GeneralizedTypeB R u 3) := by
          rw [← conjByUnit_apply (R := R) C, map_mul, hCt, hCtp1]
        have hincl_110 : markovTrace R u z s 3 (t u * conjLoop u (1 : Fin 3) * R₀) = 0 := by
          have hm : strandIncl R u 2 (t u * conjLoop u (Fin.last 1)) =
              (t u * conjLoop u (1 : Fin 3) : GeneralizedTypeB R u 3) := by
            rw [map_mul, strandIncl_t R u 1, strandIncl_conjLoop]; rfl
          rw [← hm]
          exact hincl_zero _
        rw [hprod_C, mul_assoc ((C : GeneralizedTypeB R u 3) * _),
          htr.mul_comm 3 ((C : GeneralizedTypeB R u 3) * _) (↑C⁻¹ * R₀),
          ← mul_assoc (↑C⁻¹ * R₀) C, hCR0, htr.mul_comm 3 R₀, hincl_110]
      · simp only [zpow_zero, zpow_one, Units.val_one, mul_one, unitConjLoop_zero, val_unitT]
        rw [← strandIncl_t R u 1]
        exact hincl_zero _
      · dsimp only [R₀]
        have h := markovTrace_t_zpow_conjLoop_two_sigmaRelator (z := z) u hs 1 1
        rw [hz, zero_mul] at h
        simpa using h
      · simp only [zpow_zero, zpow_one, Units.val_one, mul_one, unitConjLoop_zero, val_unitT,
          val_unitConjLoop]
        have hm : strandIncl R u 2 (t u * conjLoop u (Fin.last 1)) =
            (t u * conjLoop u (1 : Fin 3) : GeneralizedTypeB R u 3) := by
          rw [map_mul, strandIncl_t R u 1, strandIncl_conjLoop]; rfl
        rw [← hm]
        exact hincl_zero _
      · dsimp only [R₀]
        simp only [zpow_one, unitConjLoop_zero, val_unitT, val_unitConjLoop]
        have h3 := markovTrace_triple_conjLoop_sigmaRelator u hs hz 1
        have hl2 := hloop 2
        rw [show (2 : ℤ) + 1 = 1 + 2 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num] at hl2
        have hrhs0 : s (1 + 2) + ((1 + (u : R) ^ 2) * s 1 ^ 2 - s 2) * s 1 -
            (1 + (u : R) ^ 2) * s 1 * s (1 + 1) = 0 := by
          rw [show (1 + 1 : ℤ) = 2 by norm_num]
          linear_combination hl2
        rw [hrhs0] at h3
        have hinv1u : (-(u : R) * z) * (1 + (u : R) ^ 2) = 1 := by
          linear_combination -hz
        have hmul := congrArg (fun r : R ↦ (-(u : R) * z) * r) h3
        simpa only [mul_zero, ← mul_assoc, hinv1u, one_mul, zpow_one, val_unitT,
          show (⟨1, by decide⟩ : Fin 3) = 1 from rfl] using hmul
    have hmon_all : ∀ f : Fin 3 → ℤ, conjLoopMonomial (R := R) u f ∈ K := fun f ↦ by
      have hf3 : f = Fin.snoc (α := fun _ ↦ ℤ) (Fin.snoc (α := fun _ ↦ ℤ)
          (Fin.snoc (α := fun _ ↦ ℤ) (0 : Fin 0 → ℤ) (f 0)) (f 1)) (f 2) := by
        ext j; fin_cases j <;> rfl
      have hmon_eq : conjLoopMonomial (R := R) u f =
          ((unitConjLoop u (0 : Fin 3) ^ f 0 : (GeneralizedTypeB R u 3)ˣ) :
            GeneralizedTypeB R u 3) *
          ((unitConjLoop u (1 : Fin 3) ^ f 1 : (GeneralizedTypeB R u 3)ˣ) :
            GeneralizedTypeB R u 3) *
          ((unitConjLoop u (Fin.last 2) ^ f 2 : (GeneralizedTypeB R u 3)ˣ) :
            GeneralizedTypeB R u 3) := by
        nth_rw 1 [hf3]
        simp only [conjLoopMonomial_snoc, conjLoopMonomial_zero, map_one, one_mul, map_mul,
          strandIncl_unitConjLoop_zpow]
        rfl
      change markovTrace R u z s 3 (conjLoopMonomial u f * R₀) = 0
      rw [hmon_eq]
      have step2 : ∀ e₀ e₁ : ℤ, (e₀ = 0 ∨ e₀ = 1) → (e₁ = 0 ∨ e₁ = 1) →
          ∀ k₂ : ℤ, markovTrace R u z s 3
            (↑(unitConjLoop u (0 : Fin 3) ^ e₀) * ↑(unitConjLoop u (1 : Fin 3) ^ e₁) *
              ↑(unitConjLoop u (Fin.last 2) ^ k₂) * R₀) = 0 := fun e₀ e₁ he₀ he₁ k₂ ↦ by
        simpa only [mul_one] using hzpow_span (Fin.last 2)
          (↑(unitConjLoop u (0 : Fin 3) ^ e₀) * ↑(unitConjLoop u (1 : Fin 3) ^ e₁)) 1
          (by simpa using hmon8 e₀ e₁ 0 he₀ he₁ (Or.inl rfl))
          (by simpa using hmon8 e₀ e₁ 1 he₀ he₁ (Or.inr rfl)) k₂
      have step1 : ∀ e₀ : ℤ, (e₀ = 0 ∨ e₀ = 1) → ∀ k₁ k₂ : ℤ, markovTrace R u z s 3
            (↑(unitConjLoop u (0 : Fin 3) ^ e₀) * ↑(unitConjLoop u (1 : Fin 3) ^ k₁) *
              ↑(unitConjLoop u (Fin.last 2) ^ k₂) * R₀) = 0 := fun e₀ he₀ k₁ k₂ ↦
        hzpow_span (1 : Fin 3) ↑(unitConjLoop u (0 : Fin 3) ^ e₀)
          ↑(unitConjLoop u (Fin.last 2) ^ k₂) (by simpa using step2 e₀ 0 he₀ (Or.inl rfl) k₂)
          (by simpa using step2 e₀ 1 he₀ (Or.inr rfl) k₂) k₁
      simpa only [one_mul, ← mul_assoc] using hzpow_span (0 : Fin 3) 1
        (↑(unitConjLoop u (1 : Fin 3) ^ f 1) * ↑(unitConjLoop u (Fin.last 2) ^ f 2))
        (by simpa [mul_assoc] using step1 0 (Or.inl rfl) (f 1) (f 2))
        (by simpa [mul_assoc] using step1 1 (Or.inr rfl) (f 1) (f 2)) (f 0)
    intro a
    have hrepr := (conjLoopBasis R u 3).linearCombination_repr a
    change a ∈ K
    rw [← hrepr, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem K fun p _ ↦ Submodule.smul_mem K _ ?_
    rcases p with ⟨f, w⟩
    rw [conjLoopBasis_apply]
    exact hK_mul_typeA _ (hmon_all f)
  -- Induction across all strand counts m:
  intro m
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    rcases m with _ | _ | d
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · rcases d with _ | d'
      · intro i a
        have hi : i = ⟨0, by decide⟩ := Fin.eq_zero i; subst hi
        exact hbase3 a
      · have hlow : ∀ (k : ℕ) (hk : k ≤ d') (a : GeneralizedTypeB R u (d' + 4)),
            markovTrace R u z s (d' + 4) (a * sigmaRelator u ⟨k, by omega⟩) = 0 := by
          intro k hk a
          have hrel_map : sigmaRelator (R := R) (n := d' + 4) u ⟨k, by omega⟩ =
              strandIncl R u (d' + 3) (sigmaRelator (n := d' + 3) u ⟨k, by omega⟩) :=
            (strandIncl_sigmaRelator u ⟨k, by omega⟩).symm
          rw [hrel_map]
          refine LinearMap.congr_fun (stage_linearMap_ext u (F := markovTrace R u z s (d' + 4) ∘ₗ
              LinearMap.mulRight R (strandIncl R u (d' + 3)
                (sigmaRelator (n := d' + 3) u ⟨k, by omega⟩)))
            (G := 0) (fun c l ↦ ?_) (fun c₁ c₂ ↦ ?_)) a
          · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.zero_apply]
            have hcomm_rel : Commute (((unitConjLoop u (Fin.last (d' + 3)) ^ l :
                  (GeneralizedTypeB R u (d' + 4))ˣ) : GeneralizedTypeB R u (d' + 4)))
                (strandIncl R u (d' + 3) (sigmaRelator (n := d' + 3) u ⟨k, by omega⟩)) := by
              rw [strandIncl_sigmaRelator]
              have hc_aux : ∀ j : Fin (d' + 3), j.1 ≤ d' + 1 → Commute
                    (((unitConjLoop u (Fin.last (d' + 3)) ^ l :
                      (GeneralizedTypeB R u (d' + 4))ˣ) : GeneralizedTypeB R u (d' + 4)))
                    (g (n := d' + 4) u j) := fun j hj ↦ by
                have hu1 : Commute (unitConjLoop (R := R) u (Fin.last (d' + 3)))
                    (unitG (n := d' + 4) u j) := Units.ext <| by
                    simp only [Units.val_mul, val_unitConjLoop, val_unitG]
                    exact (commute_conjLoop_g_of_lt u j (Fin.last (d' + 3)) (by dsimp; omega)).eq
                rw [commute_iff_eq, ← val_unitG]
                simpa only [Units.val_mul] using congrArg Units.val (hu1.zpow_left l).eq
              have hc1 := hc_aux ⟨k, by omega⟩ (by dsimp; omega)
              have hc2 := hc_aux ⟨k + 1, by omega⟩ (by dsimp; omega)
              dsimp only [sigmaRelator]
              exact (((Commute.one_right _).add_right ((hc1.add_right hc2).smul_right _)).add_right
                (((hc1.mul_right hc2).add_right (hc2.mul_right hc1)).smul_right _)).add_right
                (((hc1.mul_right hc2).mul_right hc1).smul_right _)
            rw [mul_assoc (strandIncl R u (d' + 3) c), hcomm_rel.eq, ← mul_assoc, ← map_mul,
              htr.map_mul_conjLoop, ih ⟨k, by omega⟩ c, mul_zero]
          · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.zero_apply]
            rw [mul_assoc (_ * g (n := d' + 4) u (Fin.last (d' + 2))), ← map_mul,
              markovTrace_incl_mul_lastG_mul_incl u hs,
              htr.mul_comm (d' + 3) (c₂ * _) c₁, ← mul_assoc, ih ⟨k, by omega⟩ (c₁ * c₂), mul_zero]
        intro i a
        by_cases hi : i.1 ≤ d'
        · exact hlow i.1 hi a
        · have hi_eq : i = ⟨d' + 1, by omega⟩ := Fin.ext (by dsimp; have := i.2; omega)
          obtain ⟨B, hB⟩ := conj_sigmaRelator_succ (R := R) (n := d' + 4) u d' (by omega)
          rw [hi_eq, ← hB, conjByUnit_apply,
            ← mul_assoc a ((B : GeneralizedTypeB R u (d' + 4)) * _),
            ← mul_assoc a (B : GeneralizedTypeB R u (d' + 4)),
            htr.mul_comm (d' + 4) _ ↑B⁻¹, ← mul_assoc]
          exact hlow d' le_rfl _

variable (R) in
/-- Quotient Markov trace functional $\overline{\mathrm{tr}}_n : \mathcal{TL}_{1,n}(u) \to R$
induced when $u(1 + u^2)z + 1 = 0$ and $s$ ($s_0 = 1$) is a Kauffman-bracket loop sequence. -/
noncomputable def tlMarkovTrace {z : R} {s : ℤ → R}
    (hs : s 0 = 1) (hz : (u : R) * (1 + (u : R) ^ 2) * z + 1 = 0)
    (hloop : IsKauffmanLoopSeq u s) (n : ℕ) : TemperleyLiebTypeB R u n →ₗ[R] R where
  toFun := Quotient.lift (markovTrace R u z s n) fun a b hab ↦ sub_eq_zero.mp <| by
      rw [← map_sub]
      exact markovTrace_eq_zero_of_mem_sigmaIdeal u hs hz hloop
        ((TwoSidedIdeal.rel_iff (sigmaIdeal R u n) a b).mp hab)
  map_add' x y := by
    refine Quotient.inductionOn₂ x y fun a b ↦ ?_
    exact map_add (markovTrace R u z s n) a b
  map_smul' r x := by
    refine Quotient.inductionOn x fun a ↦ ?_
    exact map_smul (markovTrace R u z s n) r a

/-- `tlMarkovTrace` factors `markovTrace` through `toTemperleyLiebTypeB`. -/
@[simp]
theorem tlMarkovTrace_toTemperleyLiebTypeB {z : R} {s : ℤ → R} (hs : s 0 = 1)
    (hz : (u : R) * (1 + (u : R) ^ 2) * z + 1 = 0) (hloop : IsKauffmanLoopSeq u s)
    {n : ℕ} (x : GeneralizedTypeB R u n) :
    tlMarkovTrace R u hs hz hloop n (toTemperleyLiebTypeB R u n x) =
      markovTrace R u z s n x := (rfl)

/-- `tlMarkovTrace` is tracial on `TemperleyLiebTypeB R u n`. -/
theorem tlMarkovTrace_mul_comm {z : R} {s : ℤ → R} (hs : s 0 = 1)
    (hz : (u : R) * (1 + (u : R) ^ 2) * z + 1 = 0) (hloop : IsKauffmanLoopSeq u s)
    {n : ℕ} (x y : TemperleyLiebTypeB R u n) : tlMarkovTrace R u hs hz hloop n (x * y) =
      tlMarkovTrace R u hs hz hloop n (y * x) := by
  obtain ⟨a, rfl⟩ := toTemperleyLiebTypeB_surjective u n x
  obtain ⟨b, rfl⟩ := toTemperleyLiebTypeB_surjective u n y
  rw [← map_mul, ← map_mul, tlMarkovTrace_toTemperleyLiebTypeB, tlMarkovTrace_toTemperleyLiebTypeB]
  exact (isMarkovTraceTower_markovTrace u z s hs).mul_comm n a b

/-- Converse necessity under the topological braiding parameter `u * (1 + u^2) * z + 1 = 0`:
over any commutative ring `R`, if `markovTrace R u z s 3` vanishes on `sigmaIdeal R u 3`, then
`s` is necessarily a Kauffman-bracket loop sequence for `u`. -/
theorem isKauffmanLoopSeq_of_markovTrace_vanishes {z : R} {s : ℤ → R} (hs : s 0 = 1)
    (hz : (u : R) * (1 + (u : R) ^ 2) * z + 1 = 0)
    (hvanish : ∀ x ∈ sigmaIdeal R u 3, markovTrace R u z s 3 x = 0) : IsKauffmanLoopSeq u s := by
  intro k
  have hmem : (((unitT (n := 2) u ^ (k - 1) : (GeneralizedTypeB R u 3)ˣ) :
        GeneralizedTypeB R u 3) * conjLoop u ⟨1, by decide⟩ * conjLoop u (Fin.last 2)) *
      sigmaRelator u ⟨0, by decide⟩ ∈ sigmaIdeal R u 3 :=
    TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span ⟨⟨0, by decide⟩, rfl⟩)
  have heval := markovTrace_triple_conjLoop_sigmaRelator u hs hz (k - 1)
  rw [hvanish _ hmem, mul_zero, show k - 1 + 2 = k + 1 by ring,
    show k - 1 + 1 = k by ring] at heval
  linear_combination -heval

/-- Complete characterization over an integral domain `R`: for `s 0 = 1`, `markovTrace R u z s n`
vanishes on `sigmaIdeal R u n` for all `n : ℕ` (equivalently for `n = 3`) if and only if either
`u * (1 + u^2) * z + 1 = 0` and `IsKauffmanLoopSeq u s`, or else `u * z + 1 = 0` and `s` is a
multiplicative character `s (k + m) = s k * s m`. -/
theorem markovTrace_vanishes_on_sigmaIdeal_iff [IsDomain R] {z : R} {s : ℤ → R} (hs : s 0 = 1) :
    (∀ (n : ℕ), ∀ x ∈ sigmaIdeal R u n, markovTrace R u z s n x = 0) ↔
      (((u : R) * (1 + (u : R) ^ 2) * z + 1 = 0 ∧ IsKauffmanLoopSeq u s) ∨
        ((u : R) * z + 1 = 0 ∧ ∀ k m : ℤ, s (k + m) = s k * s m)) := by
  constructor
  · intro hall
    have hR0 : sigmaRelator (R := R) (n := 3) u ⟨0, by decide⟩ ∈ sigmaIdeal R u 3 :=
      TwoSidedIdeal.subset_span ⟨⟨0, by decide⟩, rfl⟩
    have hprod := markovTrace_sigmaRelator (z := z) u hs (n := 3) ⟨0, by decide⟩
    rw [hall 3 _ hR0] at hprod
    rcases mul_eq_zero.mp hprod.symm with huz | hpar
    · right
      refine ⟨huz, fun k m ↦ ?_⟩
      have hmem : (((unitT (n := 2) u ^ k : (GeneralizedTypeB R u 3)ˣ) : GeneralizedTypeB R u 3) *
          ((unitConjLoop u (Fin.last 2) ^ m : (GeneralizedTypeB R u 3)ˣ) :
            GeneralizedTypeB R u 3)) * sigmaRelator u ⟨0, by decide⟩ ∈ sigmaIdeal R u 3 :=
        TwoSidedIdeal.mul_mem_left _ _ _ hR0
      have hkm := markovTrace_t_zpow_conjLoop_two_sigmaRelator (z := z) u hs k m
      rw [hall 3 _ hmem] at hkm
      have hfactor_ne : (u : R) * (1 + (u : R) ^ 2) * z + 1 ≠ 0 := by
        have h1 : (u : R) * (1 + (u : R) ^ 2) * z + 1 = -((u : R) ^ 2) := by
          linear_combination (1 + (u : R) ^ 2) * huz
        rw [h1, neg_ne_zero]
        exact pow_ne_zero 2 u.ne_zero
      have h2 : s k * s m + (u : R) * z * s (k + m) = 0 :=
        (mul_eq_zero.mp hkm.symm).resolve_left hfactor_ne
      linear_combination s (k + m) * huz - h2
    · left
      exact ⟨hpar, isKauffmanLoopSeq_of_markovTrace_vanishes u hs hpar (hall 3)⟩
  · rintro (⟨hz, hloop⟩ | ⟨huz, hmult⟩)
    · intro n x hx
      exact markovTrace_eq_zero_of_mem_sigmaIdeal u hs hz hloop hx
    · have hs_inv : s 1 * s (-1) = 1 := by
        have h := hmult 1 (-1)
        rw [add_neg_cancel, hs] at h
        exact h.symm
      let su : Rˣ := ⟨s 1, s (-1), hs_inv, by rw [mul_comm]; exact hs_inv⟩
      have hsu_zpow : ∀ k : ℤ, ((su ^ k : Rˣ) : R) = s k := by
        intro k
        induction k using Int.induction_on with
        | zero => simp [hs]
        | succ n ih =>
          rw [zpow_add_one, Units.val_mul, ih]
          exact (hmult (n : ℤ) 1).symm
        | pred n ih =>
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih]
          exact (hmult (-(n : ℤ)) (-1)).symm
      have hquad : -(↑u⁻¹ : R) * -(↑u⁻¹ : R) = ((u : R) - ↑u⁻¹) • -(↑u⁻¹ : R) + 1 := by
        simp only [smul_eq_mul]
        linear_combination Units.mul_inv u
      let χ : (n : ℕ) → GeneralizedTypeB R u n →ₐ[R] R := fun n ↦
        lift (u := u) (n := n) su (fun _ ↦ -(↑u⁻¹ : R)) (fun _ ↦ hquad) (fun _ ↦ by ring)
          (fun _ _ ↦ by ring) (fun {_ _} _ ↦ by ring) (fun {_ _} _ ↦ by ring)
      have hχ_g : ∀ (n : ℕ) (j : Fin (n - 1)), χ n (g u j) = -(↑u⁻¹ : R) :=
        fun n j ↦ lift_g _ _ _ _ _ _ _ j
      have hχ_incl : ∀ (n : ℕ) (a : GeneralizedTypeB R u n),
          χ (n + 1) (strandIncl R u n a) = χ n a := by
        intro n
        have heq : (χ (n + 1)).comp (strandIncl R u n) = χ n := by
          rcases n with _ | d
          · exact hom_ext_zero
          · refine hom_ext ?_ fun i ↦ ?_
            · simp [χ]
            · simp [χ]
        exact fun a ↦ AlgHom.congr_fun heq a
      have hχ_conjLoop : ∀ (n : ℕ), χ (n + 1) (conjLoop u (Fin.last n)) = s 1 := by
        intro n
        induction n with
        | zero =>
          change χ 1 (conjLoop u (0 : Fin 1)) = s 1
          simp [χ, su]
        | succ d ih =>
          have hstep := conjLoop_succ (R := R) u (Fin.last d)
          rw [show (Fin.last d).succ = Fin.last (d + 1) from rfl] at hstep
          have hg_inv : χ (d + 2) (↑(unitG (n := d + 2) u (Fin.last d))⁻¹ :
              GeneralizedTypeB R u (d + 2)) = -(u : R) := by
            rw [val_inv_unitG, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
              hχ_g]
            ring
          have hprev_eq : conjLoop (R := R) u (Fin.last d).castSucc =
              strandIncl R u (d + 1) (conjLoop u (Fin.last d)) :=
            (strandIncl_conjLoop u (Fin.last d)).symm
          rw [hstep, map_mul, map_mul, hprev_eq, hχ_incl, ih, hg_inv, hχ_g]
          linear_combination s 1 * Units.inv_mul u
      have hz_eq : -(↑u⁻¹ : R) = z := by
        have h := congrArg ((↑u⁻¹ : R) * ·) huz
        linear_combination -h + z * Units.inv_mul u
      have hχ_tower : IsMarkovTraceTower R u z s (fun n ↦ (χ n).toLinearMap) :=
        { mul_comm := fun n a b ↦ by
            rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, map_mul, mul_comm]
          map_one_zero := map_one (χ 0)
          map_strandIncl := fun n a ↦ hχ_incl n a
          map_mul_lastG := fun n a ↦ by
            rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, hχ_incl, hχ_g,
              hz_eq, mul_comm]
          map_mul_conjLoop := fun n a k ↦ by
            have hunit : Units.map (χ (n + 1)).toMonoidHom (unitConjLoop u (Fin.last n)) = su :=
              Units.ext <| by
                simp only [Units.coe_map, val_unitConjLoop]
                exact hχ_conjLoop n
            have hpow : χ (n + 1)
                (((unitConjLoop u (Fin.last n) ^ k : (GeneralizedTypeB R u (n + 1))ˣ) :
                  GeneralizedTypeB R u (n + 1))) = s k := by
              change ((Units.map (χ (n + 1)).toMonoidHom
                (unitConjLoop u (Fin.last n) ^ k) : Rˣ) : R) = s k
              rw [map_zpow, hunit, hsu_zpow]
            rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, hχ_incl, hpow,
              mul_comm] }
      have htr_eq := IsMarkovTraceTower.unique (isMarkovTraceTower_markovTrace u z s hs) hχ_tower
      intro n x hx
      rw [congrFun htr_eq n]
      rw [AlgHom.toLinearMap_apply]
      have hle : sigmaIdeal R u n ≤ TwoSidedIdeal.ker (χ n).toRingHom := by
        rw [sigmaIdeal, TwoSidedIdeal.span_le]; rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
        change χ n (sigmaRelator u i) = 0
        rw [sigmaRelator]
        simp only [map_add, map_one, map_smul, map_mul, hχ_g, smul_eq_mul]
        have hu : (u : R) * ↑u⁻¹ = 1 := Units.mul_inv u
        linear_combination -(1 - (u : R) * ↑u⁻¹ + ((u : R) * ↑u⁻¹) ^ 2) * hu
      exact (TwoSidedIdeal.mem_ker (χ n).toRingHom).mp (hle hx)
end TemperleyLieb
end HeckeAlgebra.GeneralizedTypeB

