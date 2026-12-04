/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves.SteinbergTatePeriod
public import PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WeilDeligneModule
public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.WeakAdmissibility

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Steinberg Weil–Deligne Rigidity, $B_{\mathrm{st}}$ Filtered $(\varphi, N)$-Modules, and
$p = 3, 5$ Ground Realizations

Companion module to
`PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves.SteinbergTatePeriod`, formalizing the
Weil–Deligne and $p$-adic Hodge-theoretic sides of the weight-$2$ multiplicative Steinberg local
realization together with closed $0$-binder ground witnesses at $p = 3$ and $p = 5$:

1. **Weil–Deligne Steinberg rigidity**: Connects directly to `WeilDeligneModule`, proving
   indecomposability (unique $1$-dimensional `WDSubrep` is $\ker N$), unconditional Steinberg
   classification (`steinberg_wdIso_classification`: every $2$-dimensional `WDRep` of
   $\mathrm{Multiplicative}\,\mathbb{Z}$ with $N \neq 0$ and $\nu(\mathrm{Frob}) \neq 1$ is
   canonically isomorphic to $\psi_{\mathrm{unr}} \otimes \mathrm{Sp}(2)$), explicit Deligne
   monodromy weight filtration, and exact Frobenius trace and determinant formulas.
2. **Non-split Steinberg $B_{\mathrm{st}}$ filtered $(\varphi, N)$-modules**: Inside
   `FilteredPhiNModule`, constructs $D_{\mathrm{st}}(\alpha, \mathcal{L})$ over $\mathbb{Q}_p$
   with $N \neq 0$, $N^2 = 0$, $N \circ \varphi = p \cdot (\varphi \circ N)$, proves uniqueness of
   the stable line $\ker N$, Fontaine weak admissibility for every slope-$0$ unit
   $\alpha \in \mathbb{Z}_p^\times$ and every $\mathcal{L} \in \mathbb{Q}_p$,
   $\mathcal{L}$-invariant rigidity, and a sharp counterexample where $\mathrm{Fil}^1 = \ker N$
   breaks weak admissibility.
3. **Closed $0$-binder ground realizations at $p = 3$ and $p = 5$**: Explicit monodromy graphs,
   concrete split and nonsplit multiplicative curves (bridging `KodairaFiberType` at $p = 5$ and
   explicit curves at $p = 3$), Néron–Tate parameters $\|q_E\|_p < 1$, Weil–Deligne isomorphisms,
   and weakly admissible $B_{\mathrm{st}}$ modules at $p = 3$ and $p = 5$.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions $L$*, LNM **349** (1973).
* J.-M. Fontaine, *Représentations $\ell$-adiques potentiellement semi-stables*, Astérisque
  **223** (1994), 321–347.
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117–290.
* B. Mazur, J. Tate, and J. Teitelbaum, *On $p$-adic analogues of the conjectures of Birch and
  Swinnerton-Dyer*, Invent. Math. **84** (1986), 1–48.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM **151** (1994).
-/

public section

open scoped WeierstrassCurve WeierstrassCurve.Affine TensorProduct
open TauCeti WeierstrassCurve IsDiscreteValuationRing IsLocalRing
open PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction
open PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep

namespace PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves

/-! ### 1. Weil–Deligne Steinberg Rigidity, Monodromy Filtration, and Frobenius Invariants -/

section WeilDeligneSteinberg

/-- The untwisted Tate-curve Weil–Deligne representation $\mathrm{Sp}(2)$ on $K^2$. -/
@[expose] noncomputable def tateWeilDeligneRep (K : Type*) [Field K] {W : Type*} [Group W]
    (ν : W →* Kˣ) : WDRep K ν (Fin (2 : ℕ+) → K) :=
  specialRep K ν 2

/-- The twisted Steinberg Weil–Deligne representation $\psi_{\mathrm{unr}} \otimes \mathrm{Sp}(2)$.
-/
@[expose] noncomputable def twistedSteinbergWDRep (K : Type*) [Field K] {W : Type*} [Group W]
    (ν : W →* Kˣ) (ψ : W →* Kˣ) : WDRep K ν (K ⊗[K] (Fin (2 : ℕ+) → K)) :=
  (WDRep.ofChar K ν ψ).tensor (tateWeilDeligneRep K ν)

private lemma specialMonodromy_two_apply {K : Type*} [Field K] (v : Fin (2 : ℕ+) → K)
    (i : Fin (2 : ℕ+)) :
    specialMonodromy K 2 v i = if (i : ℕ) = 0 then 0 else v ⟨0, by decide⟩ := by
  rw [specialMonodromy_apply]
  split_ifs with h
  · rfl
  · congr 1; ext; dsimp; have hi : (i : ℕ) < 2 := i.isLt; omega

/-- Explicit coordinate realization of $\psi_{\mathrm{unr}} \otimes \mathrm{Sp}(2)$ on $K^2$. -/
@[expose] noncomputable def twistedSteinbergCoord (K : Type*) [Field K] {W : Type*} [Group W]
    (ν : W →* Kˣ) (ψ : W →* Kˣ) : WDRep K ν (Fin (2 : ℕ+) → K) where
  rho :=
    { toFun := fun w ↦
        { toFun := fun v i ↦ (ψ w : K) * ((ν w : K) ^ (i : ℕ)) * v i
          map_add' := fun _ _ ↦ by ext i; simp only [Pi.add_apply]; ring
          map_smul' := fun _ _ ↦ by
            ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
          invFun := fun v i ↦ ((ψ w)⁻¹ : Kˣ) * (((ν w)⁻¹ : Kˣ) : K) ^ (i : ℕ) * v i
          left_inv := fun v ↦ by
            ext i; dsimp; rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_pow]
            field_simp [(ψ w).ne_zero, pow_ne_zero (i : ℕ) (ν w).ne_zero]
          right_inv := fun v ↦ by
            ext i; dsimp; rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_pow]
            field_simp [(ψ w).ne_zero, pow_ne_zero (i : ℕ) (ν w).ne_zero] }
      map_one' := LinearEquiv.ext fun v ↦ funext fun i ↦ by
        change (ψ 1 : K) * (ν 1 : K) ^ (i : ℕ) * v i = v i; simp
      map_mul' := fun w₁ w₂ ↦ LinearEquiv.ext fun v ↦ funext fun i ↦ by
        change (ψ (w₁ * w₂) : K) * (ν (w₁ * w₂) : K) ^ (i : ℕ) * v i =
          (ψ w₁ : K) * (ν w₁ : K) ^ (i : ℕ) * ((ψ w₂ : K) * (ν w₂ : K) ^ (i : ℕ) * v i)
        rw [map_mul, map_mul, Units.val_mul, Units.val_mul, mul_pow]; ring }
  monodromy := specialMonodromy K 2
  comm_monodromy := fun w ↦ LinearMap.ext fun v ↦ funext fun i ↦ by
    change (ψ w : K) * (ν w : K) ^ (i : ℕ) * specialMonodromy K 2 v i =
      (ν w : K) * specialMonodromy K 2 (fun j ↦ (ψ w : K) * (ν w : K) ^ (j : ℕ) * v j) i
    rw [specialMonodromy_two_apply, specialMonodromy_two_apply]
    rcases i with ⟨i, hi⟩
    have hi' : i < 2 := hi
    interval_cases i
    · simp
    · simp; ring
  nilpotent_monodromy := ⟨2, specialMonodromy_pow_eq_zero (K := K) 2⟩

/-- Coordinate formula for the Weil action on `twistedSteinbergCoord K ν ψ`. -/
theorem twistedSteinbergCoord_rho_apply {K : Type*} [Field K] {W : Type*} [Group W]
    {ν : W →* Kˣ} (ψ : W →* Kˣ) (w : W) (v : Fin (2 : ℕ+) → K) (i : Fin (2 : ℕ+)) :
    (twistedSteinbergCoord K ν ψ).rho w v i = (ψ w : K) * ((ν w : K) ^ (i : ℕ)) * v i := rfl

/-- The monodromy operator on `twistedSteinbergCoord K ν ψ` is `specialMonodromy K 2`. -/
@[simp] theorem twistedSteinbergCoord_monodromy {K : Type*} [Field K] {W : Type*} [Group W]
    {ν : W →* Kˣ} (ψ : W →* Kˣ) :
    (twistedSteinbergCoord K ν ψ).monodromy = specialMonodromy K 2 := rfl

/-- Canonical Weil–Deligne isomorphism between $\psi_{\mathrm{unr}} \otimes \mathrm{Sp}(2)$ and
`twistedSteinbergCoord K ν ψ`. -/
@[expose] noncomputable def twistedSteinbergTensorIso (K : Type*) [Field K] {W : Type*} [Group W]
    (ν : W →* Kˣ) (ψ : W →* Kˣ) :
    WDIso (twistedSteinbergWDRep K ν ψ) (twistedSteinbergCoord K ν ψ) where
  toLinearEquiv := TensorProduct.lid K (Fin (2 : ℕ+) → K)
  map_rho := fun w x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a v =>
      ext i
      simp only [twistedSteinbergWDRep, tateWeilDeligneRep, WDRep.tensor_rho_tmul,
        TensorProduct.lid_tmul, WDRep.ofChar_rho_apply, specialRep_rho_apply, Pi.smul_apply,
        smul_eq_mul]
      change (ψ w : K) * a * ((ν w : K) ^ (i : ℕ) * v i) =
        (ψ w : K) * (ν w : K) ^ (i : ℕ) * (a * v i); ring
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  map_monodromy := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a v =>
      ext i
      simp only [twistedSteinbergWDRep, tateWeilDeligneRep, WDRep.tensor_monodromy_tmul,
        WDRep.ofChar_monodromy, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add,
        TensorProduct.lid_tmul, specialRep_monodromy, map_smul]; rfl
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable {K : Type*} [Field K] {W : Type*} [Group W] {ν : W →* Kˣ}

/-- Nonvanishing and nilpotency of the Steinberg monodromy operator. -/
theorem twistedSteinbergCoord_monodromy_ne_zero (ψ : W →* Kˣ) :
    (twistedSteinbergCoord K ν ψ).monodromy ≠ 0 ∧
      (twistedSteinbergCoord K ν ψ).monodromy ^ 2 = 0 := by
  refine ⟨fun h ↦ ?_, specialMonodromy_pow_eq_zero (K := K) 2⟩
  let e0 : Fin (2 : ℕ+) := ⟨0, by decide⟩; let e1 : Fin (2 : ℕ+) := ⟨1, by decide⟩
  have h1 := congr_fun (LinearMap.congr_fun h (Pi.single e0 (1 : K))) e1
  change specialMonodromy K 2 (Pi.single e0 (1 : K)) e1 = 0 at h1
  rw [specialMonodromy_two_apply] at h1
  simp only [e0, e1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Pi.single_eq_same] at h1
  exact one_ne_zero h1

/-- **Indecomposability (non-splitness)**: the unique $1$-dimensional `WDSubrep` of
`twistedSteinbergCoord K ν ψ` is $\ker N$. -/
theorem twistedSteinbergCoord_unique_oneDim_wdSubrep (ψ : W →* Kˣ)
    (S : WDSubrep (twistedSteinbergCoord K ν ψ))
    (hS : Module.finrank K S.toSubmodule = 1) :
    S.toSubmodule = LinearMap.ker (twistedSteinbergCoord K ν ψ).monodromy := by
  let e0 : Fin (2 : ℕ+) := ⟨0, by decide⟩; let e1 : Fin (2 : ℕ+) := ⟨1, by decide⟩
  have hker_dim :
      Module.finrank K (LinearMap.ker (twistedSteinbergCoord K ν ψ).monodromy) = 1 := by
    have hker : LinearMap.ker (twistedSteinbergCoord K ν ψ).monodromy =
        Submodule.span K {Pi.single e1 (1 : K)} := by
      ext v; simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hv
        have hv0 : v e0 = 0 := by
          have h1 := congr_fun hv e1
          change specialMonodromy K 2 v e1 = 0 at h1
          rw [specialMonodromy_two_apply] at h1
          exact h1
        refine ⟨v e1, funext fun i ↦ ?_⟩
        rcases i with ⟨i, hi⟩; have hi' : i < 2 := hi
        interval_cases i
        · have hne : (⟨0, hi⟩ : Fin (2 : ℕ+)) ≠ e1 := fun h ↦ by
            have := congrArg Fin.val h; simp [e1] at this
          rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne, mul_zero]
          exact hv0.symm
        · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, e1, ↓reduceIte, mul_one]
      · rintro ⟨c, rfl⟩
        ext i; change specialMonodromy K 2 (c • Pi.single e1 (1 : K)) i = 0
        rw [specialMonodromy_two_apply]
        rcases i with ⟨i, hi⟩; have hi' : i < 2 := hi
        interval_cases i
        · simp
        · have hne : (⟨0, by decide⟩ : Fin (2 : ℕ+)) ≠ e1 := by decide
          simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_of_ne hne, mul_zero]
    rw [hker]
    exact finrank_span_singleton fun h0 ↦ by
      have h1 := congr_fun h0 e1
      rw [Pi.single_eq_same] at h1; exact one_ne_zero h1
  have hle : S.toSubmodule ≤ LinearMap.ker (twistedSteinbergCoord K ν ψ).monodromy := fun v hv ↦ by
    rw [LinearMap.mem_ker]; by_contra hNv
    have hNv_ker : (twistedSteinbergCoord K ν ψ).monodromy
        ((twistedSteinbergCoord K ν ψ).monodromy v) = 0 := by
      have h2 := LinearMap.congr_fun (specialMonodromy_pow_eq_zero (K := K) 2) v
      change ((twistedSteinbergCoord K ν ψ).monodromy ^ 2) v = 0 at h2
      rwa [pow_two, mul_apply_eq_comp] at h2
    have hlin : LinearIndependent K ![v, (twistedSteinbergCoord K ν ψ).monodromy v] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hN := congrArg (twistedSteinbergCoord K ν ψ).monodromy hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
        map_zero, hNv_ker, smul_zero, add_zero] at hN
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hN).resolve_right hNv
      rw [Fin.sum_univ_two, hc0, zero_smul, zero_add] at hc
      have hc1 : c 1 = 0 := (smul_eq_zero.mp hc).resolve_right hNv
      intro i; fin_cases i <;> assumption
    have hle2 : 2 ≤ Module.finrank K S.toSubmodule := by
      let b : Fin 2 → S.toSubmodule := ![⟨v, hv⟩, ⟨_, S.monodromy_mem hv⟩]
      have hliS : LinearIndependent K b := LinearIndependent.of_comp S.toSubmodule.subtype
        (by convert hlin using 1; ext i; fin_cases i <;> rfl)
      simpa using hliS.fintype_card_le_finrank
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- **Unconditional Steinberg Rigidity Theorem**: every $2$-dimensional Weil–Deligne
representation `R : WDRep K ν V` of the unramified Weil group $\mathrm{Multiplicative}\,\mathbb{Z}$
with $N \neq 0$ and $\nu(\mathrm{Frob}) \neq 1$ is canonically isomorphic to
$\psi_{\mathrm{unr}} \otimes \mathrm{Sp}(2)$. -/
theorem steinberg_wdIso_classification {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {ν : Multiplicative ℤ →* Kˣ}
    (R : WDRep K ν V) (hdim : Module.finrank K V = 2) (hN : R.monodromy ≠ 0)
    (hν : (ν (Multiplicative.ofAdd (1 : ℤ)) : K) ≠ 1) :
    ∃ ψ : Multiplicative ℤ →* Kˣ, Nonempty (WDIso R (twistedSteinbergWDRep K ν ψ)) := by
  have hN2 : R.monodromy ^ 2 = 0 := by
    obtain ⟨m, hm⟩ := R.nilpotent_monodromy
    obtain ⟨k, _, u, hu'⟩ := (dvd_prime_pow Polynomial.prime_X m).mp
      (minpoly.dvd K R.monodromy (by simp [hm]))
    have hlc := congrArg Polynomial.leadingCoeff hu'
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow,
      (minpoly.monic (Algebra.IsIntegral.isIntegral R.monodromy)).leadingCoeff, one_mul] at hlc
    have hu0 : (u : Polynomial K).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have hu1 : (u : Polynomial K) = 1 := by
      rw [Polynomial.leadingCoeff, hu0] at hlc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hu0, hlc, map_one]
    have hmin_X : minpoly K R.monodromy = Polynomial.X ^ k := by rw [← hu', hu1, mul_one]
    have hk_le : k ≤ 2 := by
      have hdeg := Polynomial.natDegree_le_of_dvd
        (minpoly.dvd K R.monodromy (LinearMap.aeval_self_charpoly R.monodromy))
        R.monodromy.charpoly_monic.ne_zero
      rwa [hmin_X, Polynomial.natDegree_X_pow, LinearMap.charpoly_natDegree, hdim] at hdeg
    have hNk : R.monodromy ^ k = 0 := by
      have := minpoly.aeval K R.monodromy; rwa [hmin_X, map_pow, Polynomial.aeval_X] at this
    rw [← Nat.add_sub_of_le hk_le, pow_add, hNk, zero_mul]
  obtain ⟨u, hu⟩ : ∃ u : V, R.monodromy u ≠ 0 := by
    by_contra h; push Not at h; exact hN (LinearMap.ext h)
  set v₁ : V := R.monodromy u
  have hNv₁ : R.monodromy v₁ = 0 := by simpa [pow_two, v₁] using LinearMap.congr_fun hN2 u
  have hli_uv : LinearIndependent K ![u, v₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hNap := congrArg R.monodromy hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      map_zero, hNv₁, smul_zero, add_zero] at hNap
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hNap).resolve_right hu
    rw [Fin.sum_univ_two, hc0, zero_smul, zero_add] at hc
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hc).resolve_right hu
    intro i; fin_cases i <;> assumption
  let b₀ : Module.Basis (Fin 2) K V := Module.Basis.mk hli_uv (Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hli_uv, Fintype.card_fin, hdim])).ge
  let w₀ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  have hρv₁_ker : R.monodromy (R.rho w₀ v₁) = 0 := by
    have hc := R.rho_apply_monodromy w₀ v₁; rw [hNv₁, map_zero] at hc
    exact (smul_eq_zero.mp hc.symm).resolve_left (ν w₀).ne_zero
  obtain ⟨β, hβ⟩ : ∃ β : K, R.rho w₀ v₁ = β • v₁ := by
    have hx := (b₀.sum_repr (R.rho w₀ v₁)).symm
    simp only [Fin.sum_univ_two, b₀, Module.Basis.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hx
    have hNx := congrArg R.monodromy hx
    rw [hρv₁_ker, map_add, map_smul, map_smul, hNv₁, smul_zero, add_zero] at hNx
    rw [(smul_eq_zero.mp hNx.symm).resolve_right hu, zero_smul, zero_add] at hx
    exact ⟨b₀.repr (R.rho w₀ v₁) 1, hx⟩
  have hβ0 : β ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hβ; exact hu ((R.rho w₀).injective (hβ.trans (map_zero _).symm))
  let α : K := (ν w₀ : K)⁻¹ * β
  have hα0 : α ≠ 0 := mul_ne_zero (inv_ne_zero (ν w₀).ne_zero) hβ0
  obtain ⟨c, hc⟩ : ∃ c : K, R.rho w₀ u = α • u + c • v₁ := by
    have hu_eq := (b₀.sum_repr (R.rho w₀ u)).symm
    simp only [Fin.sum_univ_two, b₀, Module.Basis.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hu_eq
    have hNρ := R.rho_apply_monodromy w₀ u
    change R.rho w₀ v₁ = (ν w₀ : K) • R.monodromy (R.rho w₀ u) at hNρ
    rw [hβ, hu_eq, map_add, map_smul, map_smul, hNv₁, smul_zero, add_zero, smul_smul] at hNρ
    have hcoef : β = (ν w₀ : K) * b₀.repr (R.rho w₀ u) 0 :=
      sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hNρ, sub_self])).resolve_right hu)
    rw [show b₀.repr (R.rho w₀ u) 0 = α by simp [α, hcoef]]
      at hu_eq
    exact ⟨b₀.repr (R.rho w₀ u) 1, hu_eq⟩
  have hαβ : α - β ≠ 0 := fun h0 ↦ hν (inv_eq_one.mp
    (mul_right_cancel₀ hβ0 (by simpa [α] using sub_eq_zero.mp h0)))
  let e₀ : V := u + (c * (α - β)⁻¹) • v₁
  have hNe₀ : R.monodromy e₀ = v₁ := by simp [e₀, v₁, hNv₁]
  have hρe₀ : R.rho w₀ e₀ = α • e₀ := by
    simp only [e₀, map_add, map_smul, hc, hβ, smul_add, smul_smul]
    rw [add_assoc, ← add_smul]; congr 2; field_simp [hαβ]; ring
  have hsum2 : ∀ f : Fin (2 : ℕ+) → V,
      ∑ i, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := fun f ↦ Fin.sum_univ_two f
  let bfun : Fin (2 : ℕ+) → V := fun i ↦ if i.1 = 0 then e₀ else v₁
  have hli_e : LinearIndependent K bfun := by
    rw [Fintype.linearIndependent_iff]; intro d hd
    rw [hsum2 (fun i ↦ d i • bfun i)] at hd
    have hNap := congrArg R.monodromy hd
    simp only [bfun, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, map_add, map_smul, map_zero,
      hNe₀, hNv₁, smul_zero, add_zero] at hNap
    have hd0 : d ⟨0, by decide⟩ = 0 := (smul_eq_zero.mp hNap).resolve_right hu
    simp only [bfun, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, hd0, zero_smul, zero_add] at hd
    have hd1 : d ⟨1, by decide⟩ = 0 := (smul_eq_zero.mp hd).resolve_right hu
    intro i; rcases i with ⟨i, hi⟩; have hi' : i < 2 := hi
    interval_cases i
    · exact hd0
    · exact hd1
  let b : Module.Basis (Fin (2 : ℕ+)) K V := Module.Basis.mk hli_e (Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hli_e, Fintype.card_fin, hdim]; rfl)).ge
  let ψ : Multiplicative ℤ →* Kˣ :=
    ⟨⟨fun z ↦ (Units.mk0 α hα0) ^ (Multiplicative.toAdd z), by simp⟩, fun _ _ ↦ by simp [zpow_add]⟩
  have hρz_e₀ : ∀ w : Multiplicative ℤ, R.rho w e₀ = (ψ w : K) • e₀ := by
    have hnat : ∀ k : ℕ, R.rho (w₀ ^ k) e₀ = (α ^ k) • e₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', map_mul]
        change R.rho w₀ (R.rho (w₀ ^ k) e₀) = _
        rw [ih, map_smul, hρe₀, smul_smul, pow_succ]
    have hinv : R.rho w₀⁻¹ e₀ = α⁻¹ • e₀ := (R.rho w₀).injective (by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self,
        map_smul, hρe₀, smul_smul, inv_mul_cancel₀ hα0, one_smul])
    have hnati : ∀ k : ℕ, R.rho (w₀⁻¹ ^ k) e₀ = (α⁻¹ ^ k) • e₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', map_mul]
        change R.rho w₀⁻¹ (R.rho (w₀⁻¹ ^ k) e₀) = _
        rw [ih, map_smul, hinv, smul_smul, pow_succ]
    intro w; rw [← ofAdd_toAdd w]; generalize Multiplicative.toAdd w = z
    cases z with
    | ofNat k =>
      have hw : Multiplicative.ofAdd (Int.ofNat k) = w₀ ^ k := by
        change Multiplicative.ofAdd (k : ℤ) = (Multiplicative.ofAdd (1 : ℤ)) ^ k
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
      rw [hw]
      simpa [ψ, w₀, toAdd_ofAdd, Units.val_zpow_eq_zpow_val] using hnat k
    | negSucc k =>
      have hw : Multiplicative.ofAdd (Int.negSucc k) = w₀⁻¹ ^ (k + 1) := by
        change Multiplicative.ofAdd (Int.negSucc k) = (Multiplicative.ofAdd (1 : ℤ))⁻¹ ^ (k + 1)
        rw [← ofAdd_neg, ← ofAdd_nsmul, nsmul_eq_mul]; congr 1; omega
      have hψval : (ψ (Multiplicative.ofAdd (Int.negSucc k)) : K) = α⁻¹ ^ (k + 1) := by
        simp [ψ, zpow_negSucc, inv_pow]
      rw [hψval, hw]; exact hnati (k + 1)
  have hρz_v₁ : ∀ w : Multiplicative ℤ, R.rho w v₁ = ((ψ w : K) * (ν w : K)) • v₁ := fun w ↦ by
    have h := R.rho_apply_monodromy w e₀
    rw [hNe₀, hρz_e₀, map_smul, hNe₀, smul_smul, mul_comm] at h; exact h
  have hev : ∀ j k : Fin (2 : ℕ+), b.equivFun (b j) k = if j = k then 1 else 0 := fun j k ↦ by
    rw [Module.Basis.equivFun_apply, b.repr_self, Finsupp.single_apply]
  let iso : WDIso R (twistedSteinbergCoord K ν ψ) :=
    { toLinearEquiv := b.equivFun
      map_rho := fun w x ↦ by
        rw [(b.sum_repr x).symm, hsum2 (fun i ↦ b.repr x i • b i)]
        simp only [map_add, map_smul]
        have hb0 : b ⟨0, by decide⟩ = e₀ := by rw [Module.Basis.mk_apply]; rfl
        have hb1 : b ⟨1, by decide⟩ = v₁ := by rw [Module.Basis.mk_apply]; rfl
        rw [show R.rho w (b ⟨0, by decide⟩) = (ψ w : K) • b ⟨0, by decide⟩ by rw [hb0, hρz_e₀],
          show R.rho w (b ⟨1, by decide⟩) = ((ψ w : K) * (ν w : K)) • b ⟨1, by decide⟩ by
            rw [hb1, hρz_v₁], map_smul, map_smul]
        ext i; rcases i with ⟨i, hi⟩; have hi' : i < 2 := hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, twistedSteinbergCoord_rho_apply,
          hev, Fin.mk.injEq]
        interval_cases i <;> simp
      map_monodromy := fun x ↦ by
        rw [(b.sum_repr x).symm, hsum2 (fun i ↦ b.repr x i • b i)]
        simp only [map_add, map_smul]
        have hb0 : b ⟨0, by decide⟩ = e₀ := by rw [Module.Basis.mk_apply]; rfl
        have hb1 : b ⟨1, by decide⟩ = v₁ := by rw [Module.Basis.mk_apply]; rfl
        rw [show R.monodromy (b ⟨0, by decide⟩) = b ⟨1, by decide⟩ by rw [hb0, hb1, hNe₀],
          show R.monodromy (b ⟨1, by decide⟩) = 0 by rw [hb1, hNv₁], map_zero, smul_zero, add_zero]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change b.repr x ⟨0, by decide⟩ * b.equivFun (b ⟨1, by decide⟩) i =
          b.repr x ⟨0, by decide⟩ *
            specialMonodromy K 2 (b.equivFun (b ⟨0, by decide⟩)) i +
          b.repr x ⟨1, by decide⟩ *
            specialMonodromy K 2 (b.equivFun (b ⟨1, by decide⟩)) i
        rw [specialMonodromy_two_apply, specialMonodromy_two_apply]
        simp only [hev]
        rcases i with ⟨i, hi⟩; have hi' : i < 2 := hi
        interval_cases i <;> simp }
  exact ⟨ψ, ⟨iso.trans (twistedSteinbergTensorIso K ν ψ).symm⟩⟩

/-- Explicit Deligne monodromy weight filtration on `twistedSteinbergCoord K ν ψ`:
$M_{-2} = \bot$, $M_{-1} = M_0 = \ker N$, $M_1 = \top$. -/
theorem twistedSteinbergCoord_monodromyFiltration (ψ : W →* Kˣ) :
    let N := (twistedSteinbergCoord K ν ψ).monodromy
    monodromyFiltration N (-2) = ⊥ ∧ monodromyFiltration N (-1) = LinearMap.ker N ∧
      monodromyFiltration N 0 = LinearMap.ker N ∧ monodromyFiltration N 1 = ⊤ := by
  intro N
  have hN2 : N ^ 2 = 0 := specialMonodromy_pow_eq_zero (K := K) 2
  have hbot : monodromyFiltration N (-2) = ⊥ := monodromyFiltration_eq_bot N hN2 (by omega)
  have htop : monodromyFiltration N 1 = ⊤ := monodromyFiltration_eq_top N hN2 (by omega)
  have hrk : LinearMap.range N = LinearMap.ker N := by
    ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨u, rfl⟩
      have h := LinearMap.congr_fun hN2 u
      rwa [pow_two, mul_apply_eq_comp] at h
    · intro hv
      let e0 : Fin (2 : ℕ+) := ⟨0, by decide⟩; let e1 : Fin (2 : ℕ+) := ⟨1, by decide⟩
      have hv0 : v e0 = 0 := by
        have h1 := congr_fun hv e1
        change specialMonodromy K 2 v e1 = 0 at h1
        rw [specialMonodromy_two_apply] at h1; exact h1
      refine ⟨Pi.single e0 (v e1), funext fun i ↦ ?_⟩
      change specialMonodromy K 2 (Pi.single e0 (v e1)) i = v i
      rw [specialMonodromy_two_apply]
      rcases i with ⟨i, hi⟩; have hi' : i < 2 := hi
      interval_cases i
      · exact hv0.symm
      · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, e0, e1, Pi.single_eq_same]
  have hm1 : monodromyFiltration N (-1) = LinearMap.ker N := le_antisymm
    (by have h := monodromyFiltration_le_map_pow N (j := -1) (k := 1) (by omega)
        rw [show (-1 : ℤ) + 2 * (1 : ℕ) = 1 by norm_num, htop, pow_one,
          ← LinearMap.range_eq_map, hrk] at h
        exact h)
    (by rw [← hrk]; rintro y ⟨u, rfl⟩
        exact monodromyFiltration_map_le N 1 ⟨u, by rw [htop]; trivial, rfl⟩)
  have hm0 : monodromyFiltration N 0 = LinearMap.ker N := le_antisymm
    (fun x hx ↦ LinearMap.mem_ker.mpr <| by
      have h := monodromyFiltration_map_le N 0 ⟨x, hx, rfl⟩
      rw [show (0 : ℤ) - 2 = -2 by norm_num, hbot, Submodule.mem_bot] at h; exact h)
    (hm1 ▸ monodromyFiltration_mono N (by omega))
  exact ⟨hbot, hm1, hm0, htop⟩

/-- Exact Frobenius trace and determinant on `twistedSteinbergCoord K ν ψ`:
$\mathrm{tr}(\rho(w)) = \psi(w)(1 + \nu(w))$ and $\det(\rho(w)) = \psi(w)^2 \nu(w)$. -/
theorem twistedSteinbergCoord_trace_det (ψ : W →* Kˣ) (w : W) :
    LinearMap.trace K _ ((twistedSteinbergCoord K ν ψ).rho w).toLinearMap =
      (ψ w : K) * (1 + (ν w : K)) ∧
    LinearMap.det ((twistedSteinbergCoord K ν ψ).rho w).toLinearMap =
      (ψ w : K) ^ 2 * (ν w : K) := by
  let b := Pi.basisFun K (Fin (2 : ℕ+))
  have hmat :
      LinearMap.toMatrix b b ((twistedSteinbergCoord K ν ψ).rho w).toLinearMap =
      Matrix.diagonal (fun i : Fin (2 : ℕ+) ↦ if i.1 = 0 then (ψ w : K) else
        (ψ w : K) * (ν w : K)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_coe]
    simp only [b, Pi.basisFun_repr, Pi.basisFun_apply, twistedSteinbergCoord_rho_apply,
      Matrix.diagonal_apply]
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have hi' : i < 2 := hi; have hj' : j < 2 := hj
    interval_cases i <;> interval_cases j
    · simp only [↓reduceIte, pow_zero, mul_one,
        show (⟨0, hi⟩ : Fin (2 : ℕ+)) = ⟨0, hj⟩ from rfl, Pi.single_eq_same]
    · have hne : (⟨0, hi⟩ : Fin (2 : ℕ+)) ≠ ⟨1, hj⟩ := fun h ↦ by cases h
      simp only [hne, ↓reduceIte, Pi.single_eq_of_ne hne, mul_zero]
    · have hne : (⟨1, hi⟩ : Fin (2 : ℕ+)) ≠ ⟨0, hj⟩ := fun h ↦ by cases h
      simp only [hne, ↓reduceIte, Pi.single_eq_of_ne hne, mul_zero]
    · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, pow_one,
        show (⟨1, hi⟩ : Fin (2 : ℕ+)) = ⟨1, hj⟩ from rfl, Pi.single_eq_same, mul_one]
  refine ⟨?_, ?_⟩
  · rw [LinearMap.trace_eq_matrix_trace K b, hmat, Matrix.trace_diagonal,
      show (∑ i : Fin (2 : ℕ+), (if i.1 = 0 then (ψ w : K) else (ψ w : K) * (ν w : K))) =
        (ψ w : K) + (ψ w : K) * (ν w : K) from Fin.sum_univ_two _]
    ring
  · rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal,
      show (∏ i : Fin (2 : ℕ+), (if i.1 = 0 then (ψ w : K) else (ψ w : K) * (ν w : K))) =
        (ψ w : K) * ((ψ w : K) * (ν w : K)) from Fin.prod_univ_two _]
    ring

end WeilDeligneSteinberg

/-! ### 2. Non-Split Steinberg $B_{\mathrm{st}}$ Filtered $(\varphi, N)$-Modules -/

section SteinbergFilteredPhiNModule

variable (p : ℕ) [hp : Fact p.Prime]

private lemma hodgeEndpoint_unit_step {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] (F : ℤ → Submodule ℚ_[p] V) (hF : Antitone F)
    (htop : ∀ i ≤ 0, F i = ⊤) (hbot : ∀ i ≥ 2, F i = ⊥) :
    Submodule.hodgeEndpoint F = (Module.finrank ℚ_[p] (F 1) : ℤ) := by
  rw [Submodule.hodgeEndpoint_eq_neg_mul_finrank_add_sum_range hF 1
      (fun i hi ↦ htop i (by omega)) (fun i hi ↦ hbot i (by omega)),
    show 2 * 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : F (-(1 : ℕ) + (0 : ℕ) + 1) = ⊤ := htop _ (by omega)
  have h1 : F (-(1 : ℕ) + (1 : ℕ) + 1) = F 1 := congrArg F (by norm_num)
  rw [h0, h1, finrank_top]
  push_cast; ring

/-- The $2$-dimensional Steinberg filtered $(\varphi, N)$-module $D_{\mathrm{st}}(\alpha,
\mathcal{L})$ over $\mathbb{Q}_p$: $\varphi(e_0) = \alpha p\, e_0$, $\varphi(e_1) = \alpha\, e_1$,
$N(e_0) = e_1$, $N(e_1) = 0$, $\mathrm{Fil}^1 D = \mathbb{Q}_p \cdot (e_0 + \mathcal{L} e_1)$. -/
@[expose] noncomputable def steinbergPhiNModule (α : ℚ_[p]ˣ) (L : ℚ_[p]) :
    FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (Fin 2 → ℚ_[p]) where
  frobenius :=
    { toFun := fun v ↦ ![(α : ℚ_[p]) * (p : ℚ_[p]) * v 0, (α : ℚ_[p]) * v 1]
      invFun := fun v ↦ ![((α : ℚ_[p]) * (p : ℚ_[p]))⁻¹ * v 0, (α : ℚ_[p])⁻¹ * v 1]
      left_inv := fun v ↦ by
        have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        ext i; fin_cases i <;> dsimp
        · rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero α.ne_zero hp0), one_mul]
        · rw [← mul_assoc, inv_mul_cancel₀ α.ne_zero, one_mul]
      right_inv := fun v ↦ by
        have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        ext i; fin_cases i <;> dsimp
        · rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero α.ne_zero hp0), one_mul]
        · rw [← mul_assoc, mul_inv_cancel₀ α.ne_zero, one_mul]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  monodromy :=
    { toFun := fun v ↦ ![0, v 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  filtration := fun i ↦
    if i ≤ 0 then ⊤
    else if i = 1 then Submodule.span ℚ_[p] {(1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (![1, L] : Fin 2 → ℚ_[p])}
    else ⊥
  monodromy_nilpotent := ⟨2, LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  monodromy_frobenius := fun v ↦ by
    ext i; fin_cases i
    · change (0 : ℚ_[p]) = (p : ℚ_[p]) * ((α : ℚ_[p]) * (p : ℚ_[p]) * 0); ring
    · change (α : ℚ_[p]) * (p : ℚ_[p]) * v 0 = (p : ℚ_[p]) * ((α : ℚ_[p]) * v 0); ring
  filtration_exhaustiveSeparatedDecreasing :=
    ⟨fun i j hij ↦ by
      dsimp only; split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega,
     top_unique (le_iSup_of_le 0 (by simp)), bot_unique (iInf_le_of_le 2 (by simp))⟩

/-- Coordinate formula for Frobenius on `steinbergPhiNModule p α L`. -/
@[simp] theorem steinbergPhiNModule_frobenius_apply (α : ℚ_[p]ˣ) (L : ℚ_[p])
    (v : Fin 2 → ℚ_[p]) :
    (steinbergPhiNModule p α L).frobenius v =
      ![(α : ℚ_[p]) * (p : ℚ_[p]) * v 0, (α : ℚ_[p]) * v 1] := rfl

/-- Coordinate formula for the monodromy operator on `steinbergPhiNModule p α L`. -/
@[simp] theorem steinbergPhiNModule_monodromy_apply (α : ℚ_[p]ˣ) (L : ℚ_[p])
    (v : Fin 2 → ℚ_[p]) :
    (steinbergPhiNModule p α L).monodromy v = ![0, v 0] := rfl

/-- The Steinberg $B_{\mathrm{st}}$ monodromy satisfies $N \neq 0$, $N^2 = 0$, and
$N(\varphi(x)) = p \cdot \varphi(N(x))$. -/
theorem steinbergPhiNModule_monodromy_props (α : ℚ_[p]ˣ) (L : ℚ_[p]) :
    (steinbergPhiNModule p α L).monodromy ≠ 0 ∧
      (steinbergPhiNModule p α L).monodromy ^ 2 = 0 ∧
      ∀ x, (steinbergPhiNModule p α L).monodromy ((steinbergPhiNModule p α L).frobenius x) =
        (p : ℚ_[p]) • (steinbergPhiNModule p α L).frobenius
          ((steinbergPhiNModule p α L).monodromy x) :=
  ⟨fun h ↦ one_ne_zero (congr_fun (LinearMap.congr_fun h ![1, 0]) 1),
   LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl,
   (steinbergPhiNModule p α L).monodromy_frobenius⟩

/-- **Non-splitness**: the unique $1$-dimensional $(\varphi, N)$-stable subspace of
`steinbergPhiNModule p α L` is $\ker N = \mathbb{Q}_p e_1$. -/
theorem steinbergPhiNModule_unique_stable_line (α : ℚ_[p]ˣ) (L : ℚ_[p])
    {D' : Submodule ℚ_[p] (Fin 2 → ℚ_[p])} (hD' : (steinbergPhiNModule p α L).IsPhiNStable D')
    (hdim : Module.finrank ℚ_[p] D' = 1) :
    D' = LinearMap.ker (steinbergPhiNModule p α L).monodromy := by
  have hker_dim :
      Module.finrank ℚ_[p] (LinearMap.ker (steinbergPhiNModule p α L).monodromy) = 1 := by
    have hker : LinearMap.ker (steinbergPhiNModule p α L).monodromy =
        Submodule.span ℚ_[p] {(![0, 1] : Fin 2 → ℚ_[p])} := by
      ext v; simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hv
        have hv0 : v 0 = 0 := by simpa [steinbergPhiNModule] using congr_fun hv 1
        exact ⟨v 1, funext fun i ↦ by fin_cases i <;> [simpa using hv0.symm; simp]⟩
      · rintro ⟨_, h⟩; subst h; ext i; fin_cases i <;> simp [steinbergPhiNModule]
    rw [hker]; exact finrank_span_singleton (fun h ↦ one_ne_zero (congr_fun h 1))
  have hle : D' ≤ LinearMap.ker (steinbergPhiNModule p α L).monodromy := fun v hv ↦ by
    rw [LinearMap.mem_ker]; by_contra hNv
    have hv0 : v 0 ≠ 0 := fun h0 ↦
      hNv (funext fun i ↦ by fin_cases i <;> simp [steinbergPhiNModule, h0])
    have hli : LinearIndependent ℚ_[p] ![v, (steinbergPhiNModule p α L).monodromy v] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc0 : c 0 = 0 := (mul_eq_zero.mp (by
        simpa [Fin.sum_univ_two, steinbergPhiNModule] using congr_fun hc 0)).resolve_right hv0
      have hc1 : c 1 = 0 := (mul_eq_zero.mp (by
        simpa [Fin.sum_univ_two, steinbergPhiNModule, hc0] using congr_fun hc 1)).resolve_right hv0
      intro i; fin_cases i <;> assumption
    have hle2 : 2 ≤ Module.finrank ℚ_[p] D' := by
      let b : Fin 2 → D' := ![⟨v, hv⟩, ⟨_, hD'.2 v hv⟩]
      have hcomp : D'.subtype ∘ b = ![v, (steinbergPhiNModule p α L).monodromy v] :=
        funext fun i ↦ by fin_cases i <;> rfl
      have hliS : LinearIndependent ℚ_[p] b :=
        LinearIndependent.of_comp D'.subtype (by rw [hcomp]; exact hli)
      simpa using hliS.fintype_card_le_finrank
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- The Newton endpoint of `steinbergPhiNModule p α L` equals $1$ whenever $v_p(\alpha) = 0$. -/
theorem steinbergPhiNModule_newtonEndpoint (α : ℚ_[p]ˣ) (L : ℚ_[p])
    (hα : (α : ℚ_[p]).valuation = 0) :
    (steinbergPhiNModule p α L).newtonEndpoint Padic.addValuation = 1 := by
  let b := Pi.basisFun ℚ_[p] (Fin 2)
  rw [FilteredPhiNModule.newtonEndpoint_def,
    LinearEquiv.newtonEndpoint_eq_basis (AddValuation.isSigmaInvariant_id _) b,
    Module.Basis.newtonEndpoint_def]
  have hmat : b.semilinearToMatrix (steinbergPhiNModule p α L).frobenius.toLinearMap =
      Matrix.diagonal ![(α : ℚ_[p]) * (p : ℚ_[p]), (α : ℚ_[p])] := by
    ext i j
    rw [Module.Basis.semilinearToMatrix_apply, LinearEquiv.coe_coe,
      steinbergPhiNModule_frobenius_apply]
    fin_cases i <;> fin_cases j <;> simp [b, Pi.basisFun_apply, Pi.basisFun_repr]
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two]; dsimp
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [AddValuation.intVal_def,
    Padic.addValuation.apply (mul_ne_zero (mul_ne_zero α.ne_zero hp0) α.ne_zero),
    Padic.valuation_mul (mul_ne_zero α.ne_zero hp0) α.ne_zero,
    Padic.valuation_mul α.ne_zero hp0, hα, Padic.valuation_p]; norm_num

/-- The Hodge endpoint of `steinbergPhiNModule p α L` equals $1$. -/
theorem steinbergPhiNModule_hodgeEndpoint (α : ℚ_[p]ˣ) (L : ℚ_[p]) :
    (steinbergPhiNModule p α L).hodgeEndpoint = 1 := by
  let M := steinbergPhiNModule p α L
  rw [FilteredPhiNModule.hodgeEndpoint_def, hodgeEndpoint_unit_step p M.filtration
    M.filtration_exhaustiveSeparatedDecreasing.antitone
    (fun i hi ↦ by simp [M, steinbergPhiNModule, hi])
    (fun i hi ↦ by simp [M, steinbergPhiNModule, show ¬(i ≤ 0) by omega, show i ≠ 1 by omega])]
  have hne : ((1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (![1, L] : Fin 2 → ℚ_[p])) ≠ 0 := fun h0 ↦ by
    have h1 : (![1, L] : Fin 2 → ℚ_[p]) = 0 := by
      simpa using congrArg (TensorProduct.lid ℚ_[p] _) h0
    exact one_ne_zero (congr_fun h1 0)
  have h1 : M.filtration 1 =
      Submodule.span ℚ_[p] {(1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (![1, L] : Fin 2 → ℚ_[p])} := by
    simp [M, steinbergPhiNModule]
  rw [h1, finrank_span_singleton hne]; rfl

private lemma ker_newtonEndpoint_eq_zero (α : ℚ_[p]ˣ) (L : ℚ_[p])
    (hα : (α : ℚ_[p]).valuation = 0)
    (M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (Fin 2 → ℚ_[p]))
    (hφ : M.frobenius = (steinbergPhiNModule p α L).frobenius)
    (hN : M.monodromy = (steinbergPhiNModule p α L).monodromy)
    {D' : Submodule ℚ_[p] (Fin 2 → ℚ_[p])} (hD' : M.IsPhiNStable D')
    (hker : D' = LinearMap.ker M.monodromy) (h1 : Module.finrank ℚ_[p] D' = 1) :
    (M.subobject D' hD').newtonEndpoint Padic.addValuation = 0 := by
  let e₁ : D' := ⟨![0, 1], by rw [hker, hN]; ext i; fin_cases i <;> rfl⟩
  have he₁ : e₁ ≠ 0 := fun h ↦ one_ne_zero (congr_fun (congrArg Subtype.val h) 1)
  let b1 : Module.Basis (Fin 1) ℚ_[p] D' := Module.Basis.mk (linearIndependent_unique_iff.mpr he₁)
    (Submodule.eq_top_of_finrank_eq (by rw [Set.range_const, finrank_span_singleton he₁, h1])).ge
  rw [FilteredPhiNModule.newtonEndpoint_def,
    LinearEquiv.newtonEndpoint_eq_basis (AddValuation.isSigmaInvariant_id _) b1,
    Module.Basis.newtonEndpoint_def]
  have hφe₁ : (M.subobject D' hD').frobenius e₁ = (α : ℚ_[p]) • e₁ := by
    apply Subtype.ext; change M.frobenius e₁.1 = _
    rw [hφ, steinbergPhiNModule_frobenius_apply]
    ext i; fin_cases i <;> simp [e₁]
  have hmat : b1.semilinearToMatrix (M.subobject D' hD').frobenius.toLinearMap =
      Matrix.of fun _ _ ↦ (α : ℚ_[p]) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    have hb0 : b1 0 = e₁ := by simp [b1]
    rw [Module.Basis.semilinearToMatrix_apply, LinearEquiv.coe_coe, hb0, hφe₁, map_smul, ← hb0,
      b1.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]; rfl
  rw [hmat, Matrix.det_fin_one]
  change Padic.addValuation.intVal (α : ℚ_[p]) = 0
  rw [AddValuation.intVal_def, Padic.addValuation.apply α.ne_zero, hα]; rfl

/-- **Fontaine Weak Admissibility**: for every unit $\alpha \in \mathbb{Z}_p^\times$
($v_p(\alpha) = 0$) and every $\mathcal{L} \in \mathbb{Q}_p$, `steinbergPhiNModule p α L` is
weakly admissible relative to `Padic.addValuation`. -/
theorem steinbergPhiNModule_isWeaklyAdmissible (α : ℚ_[p]ˣ) (L : ℚ_[p])
    (hα : (α : ℚ_[p]).valuation = 0) :
    (steinbergPhiNModule p α L).IsWeaklyAdmissible Padic.addValuation := by
  let M := steinbergPhiNModule p α L
  have hN := steinbergPhiNModule_newtonEndpoint p α L hα
  have hH := steinbergPhiNModule_hodgeEndpoint p α L
  refine ⟨hN.trans hH.symm, fun D' hD' ↦ ?_⟩
  have hle2 : Module.finrank ℚ_[p] D' ≤ 2 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le D'
  have hcases : Module.finrank ℚ_[p] D' = 0 ∨ Module.finrank ℚ_[p] D' = 1 ∨
      Module.finrank ℚ_[p] D' = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have _ : Subsingleton D' := Module.finrank_zero_iff.mp h0
    have _ : Subsingleton (ℚ_[p] ⊗[ℚ_[p]] D') :=
      Module.finrank_zero_iff.mp (by rw [Module.finrank_baseChange, h0])
    have hH0 : (M.subobject D' hD').hodgeEndpoint = 0 := by
      rw [FilteredPhiNModule.hodgeEndpoint_def, hodgeEndpoint_unit_step p _
        (M.subobject D' hD').filtration_exhaustiveSeparatedDecreasing.antitone
        (fun _ _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _),
        Module.finrank_zero_of_subsingleton]; rfl
    have hN0 : (M.subobject D' hD').newtonEndpoint Padic.addValuation = 0 := by
      let b0 : Module.Basis (Fin 0) ℚ_[p] D' :=
        Module.Basis.mk (v := Fin.elim0) linearIndependent_empty_type (fun x _ ↦ by
          rw [Subsingleton.elim x 0]; exact zero_mem _)
      rw [FilteredPhiNModule.newtonEndpoint_def,
        LinearEquiv.newtonEndpoint_eq_basis (AddValuation.isSigmaInvariant_id _) b0,
        Module.Basis.newtonEndpoint_def, Matrix.det_isEmpty, AddValuation.intVal_one]
    change (M.subobject D' hD').hodgeEndpoint ≤
      (M.subobject D' hD').newtonEndpoint Padic.addValuation
    omega
  · have hker : D' = LinearMap.ker M.monodromy :=
      steinbergPhiNModule_unique_stable_line p α L hD' h1
    have hN1 := ker_newtonEndpoint_eq_zero p α L hα M rfl rfl hD' hker h1
    have hval_lid : ∀ w : ℚ_[p] ⊗[ℚ_[p]] D',
        TensorProduct.lid ℚ_[p] (Fin 2 → ℚ_[p]) (D'.subtype.baseChange ℚ_[p] w) =
          (TensorProduct.lid ℚ_[p] D' w : Fin 2 → ℚ_[p]) := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul _ _ => simp [LinearMap.baseChange_tmul]
      | add _ _ hx hy => rw [map_add, map_add, map_add, Submodule.coe_add, hx, hy]
    have hfil1 : (M.subobject D' hD').filtration 1 = ⊥ := eq_bot_iff.mpr fun z hz ↦ by
      rw [Submodule.mem_bot]
      have hmap : D'.subtype.baseChange ℚ_[p] z ∈
          Submodule.span ℚ_[p] {(1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (![1, L] : Fin 2 → ℚ_[p])} := by
        simpa [M, steinbergPhiNModule] using hz
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmap
      have hcomp := congrArg (TensorProduct.lid ℚ_[p] (Fin 2 → ℚ_[p])) hc
      rw [hval_lid, map_smul, TensorProduct.lid_tmul, one_smul] at hcomp
      have hmem : (TensorProduct.lid ℚ_[p] D' z : Fin 2 → ℚ_[p]) ∈ LinearMap.ker M.monodromy := by
        rw [← hker]; exact (TensorProduct.lid ℚ_[p] D' z).2
      have h0_eq : (TensorProduct.lid ℚ_[p] D' z : Fin 2 → ℚ_[p]) 0 = 0 :=
        congr_fun (LinearMap.mem_ker.mp hmem) 1
      have hc0 : c = 0 := by simpa [h0_eq] using congr_fun hcomp 0
      rw [hc0, zero_smul] at hcomp
      exact (TensorProduct.lid ℚ_[p] D').injective (Subtype.ext (by simpa using hcomp.symm))
    have hH1 : (M.subobject D' hD').hodgeEndpoint = 0 := by
      rw [FilteredPhiNModule.hodgeEndpoint_def, hodgeEndpoint_unit_step p _
        (M.subobject D' hD').filtration_exhaustiveSeparatedDecreasing.antitone
        (fun i hi ↦ by
          rw [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply,
            show M.filtration i = ⊤ by simp [M, steinbergPhiNModule, hi], Submodule.comap_top])
        (fun i hi ↦ eq_bot_iff.mpr
          (((M.subobject D' hD').filtration_exhaustiveSeparatedDecreasing.antitone
            (show (1 : ℤ) ≤ i by omega)).trans hfil1.le)),
        hfil1, finrank_bot]; rfl
    change (M.subobject D' hD').hodgeEndpoint ≤
      (M.subobject D' hD').newtonEndpoint Padic.addValuation
    omega
  · have htop : D' = ⊤ := Submodule.eq_top_of_finrank_eq (by rwa [Module.finrank_fin_fun])
    let eTop : D' ≃ₗ[ℚ_[p]] (Fin 2 → ℚ_[p]) :=
      (LinearEquiv.ofEq D' ⊤ htop).trans Submodule.topEquiv
    have hN2 : (M.subobject D' hD').newtonEndpoint Padic.addValuation = 1 := by
      let b2 := (Pi.basisFun ℚ_[p] (Fin 2)).map eTop.symm
      rw [FilteredPhiNModule.newtonEndpoint_def,
        LinearEquiv.newtonEndpoint_eq_basis (AddValuation.isSigmaInvariant_id _) b2,
        Module.Basis.newtonEndpoint_def]
      have hmat : b2.semilinearToMatrix (M.subobject D' hD').frobenius.toLinearMap =
          Matrix.diagonal ![(α : ℚ_[p]) * (p : ℚ_[p]), (α : ℚ_[p])] := by
        ext i j
        have heq : (M.subobject D' hD').frobenius (b2 j) =
            eTop.symm (M.frobenius (Pi.basisFun ℚ_[p] (Fin 2) j)) := Subtype.ext rfl
        rw [Module.Basis.semilinearToMatrix_apply, LinearEquiv.coe_coe, heq]
        simp only [b2, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
          LinearEquiv.apply_symm_apply]
        change (M.frobenius (Pi.basisFun ℚ_[p] (Fin 2) j)) i = _
        rw [show M.frobenius (Pi.basisFun ℚ_[p] (Fin 2) j) =
          ![(α : ℚ_[p]) * (p : ℚ_[p]) * (Pi.basisFun ℚ_[p] (Fin 2) j) 0,
            (α : ℚ_[p]) * (Pi.basisFun ℚ_[p] (Fin 2) j) 1] from rfl]
        fin_cases i <;> fin_cases j <;> simp [Pi.basisFun_apply]
      rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two]; dsimp
      have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      rw [AddValuation.intVal_def,
        Padic.addValuation.apply (mul_ne_zero (mul_ne_zero α.ne_zero hp0) α.ne_zero),
        Padic.valuation_mul (mul_ne_zero α.ne_zero hp0) α.ne_zero,
        Padic.valuation_mul α.ne_zero hp0, hα, Padic.valuation_p]; norm_num
    have hH2 : (M.subobject D' hD').hodgeEndpoint = 1 := by
      have hpull := @Submodule.hodgeEndpoint_pullback_linearEquiv ℚ_[p]
        (ℚ_[p] ⊗[ℚ_[p]] (Fin 2 → ℚ_[p])) (ℚ_[p] ⊗[ℚ_[p]] D') _ _ _ _ _
        (eTop.baseChange ℚ_[p] ℚ_[p] D' (Fin 2 → ℚ_[p])) M.filtration
      have hcomp : D'.subtype.baseChange ℚ_[p] =
          (eTop.baseChange ℚ_[p] ℚ_[p] D' (Fin 2 → ℚ_[p])).toLinearMap :=
        TensorProduct.ext' fun _ _ ↦ rfl
      have hfeq : (M.subobject D' hD').filtration =
          Submodule.pullbackZFiltration
            (eTop.baseChange ℚ_[p] ℚ_[p] D' (Fin 2 → ℚ_[p])).toLinearMap M.filtration := by
        funext i; ext z
        simp [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply, hcomp]
      rw [FilteredPhiNModule.hodgeEndpoint_def, hfeq, hpull, ← FilteredPhiNModule.hodgeEndpoint_def,
        hH]
    change (M.subobject D' hD').hodgeEndpoint ≤
      (M.subobject D' hD').newtonEndpoint Padic.addValuation
    omega

/-- **$\mathcal{L}$-invariant rigidity**: $D_{\mathrm{st}}(\alpha, \mathcal{L}_1) \cong
D_{\mathrm{st}}(\alpha, \mathcal{L}_2)$ as filtered $(\varphi, N)$-modules iff
$\mathcal{L}_1 = \mathcal{L}_2$. -/
theorem steinbergPhiNModule_L_invariant_rigidity (α : ℚ_[p]ˣ) (L₁ L₂ : ℚ_[p]) :
    (∃ f : (Fin 2 → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin 2 → ℚ_[p]),
      (∀ x, f ((steinbergPhiNModule p α L₁).frobenius x) =
        (steinbergPhiNModule p α L₂).frobenius (f x)) ∧
      (∀ x, f ((steinbergPhiNModule p α L₁).monodromy x) =
        (steinbergPhiNModule p α L₂).monodromy (f x)) ∧
      (∀ i, ((steinbergPhiNModule p α L₁).filtration i).map
        (f.toLinearMap.baseChange ℚ_[p]) = (steinbergPhiNModule p α L₂).filtration i)) ↔
      L₁ = L₂ := by
  constructor
  · rintro ⟨f, hφ, hN, hfil⟩
    have hp1 : (p : ℚ_[p]) ≠ 1 := fun h1 ↦ hp.out.ne_one (Nat.cast_inj.mp h1)
    have hf0_ker : (f ![0, 1]) 0 = 0 := by
      have h := hN ![0, 1]
      rw [show (steinbergPhiNModule p α L₁).monodromy ![0, 1] = 0 by ext i; fin_cases i <;> rfl,
        map_zero] at h
      exact (congr_fun h 1).symm
    have hdiag : (f ![1, 0]) 1 = 0 := by
      have h := congr_fun (hφ ![1, 0]) 1
      change (f ![((α : ℚ_[p]) * (p : ℚ_[p]) * 1), ((α : ℚ_[p]) * 0)]) 1 =
        (α : ℚ_[p]) * (f ![1, 0]) 1 at h
      simp only [mul_one, mul_zero] at h
      have hsm : f ![((α : ℚ_[p]) * (p : ℚ_[p])), 0] =
          ((α : ℚ_[p]) * (p : ℚ_[p])) • f ![1, 0] := by
        rw [← map_smul]; congr 1; ext i; fin_cases i <;> simp
      rw [hsm, Pi.smul_apply, smul_eq_mul] at h
      exact (mul_eq_zero.mp (show ((α : ℚ_[p]) * ((p : ℚ_[p]) - 1)) * (f ![1, 0]) 1 = 0 by
        linear_combination h)).resolve_left (mul_ne_zero α.ne_zero (sub_ne_zero.mpr hp1))
    have hscale : (f ![0, 1]) 1 = (f ![1, 0]) 0 := by
      have h := congr_fun (hN ![1, 0]) 1
      rwa [show (steinbergPhiNModule p α L₁).monodromy ![1, 0] = ![0, 1] by
        ext i; fin_cases i <;> rfl] at h
    set c : ℚ_[p] := (f ![1, 0]) 0
    have hc0 : c ≠ 0 := fun hc ↦ by
      have hfz : f ![1, 0] = 0 := funext fun i ↦ by fin_cases i <;> [exact hc; exact hdiag]
      exact one_ne_zero (congr_fun (f.injective (hfz.trans (map_zero f).symm)) 0)
    have hf_vec : f ![1, L₁] = ![c, c * L₁] := by
      rw [show (![1, L₁] : Fin 2 → ℚ_[p]) = ![1, 0] + L₁ • ![0, 1] by ext i; fin_cases i <;> simp,
        map_add, map_smul]
      ext i; fin_cases i <;> simp [c, hf0_ker, hdiag, hscale, mul_comm]
    have hmem : (f.toLinearMap.baseChange ℚ_[p])
        ((1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (![1, L₁] : Fin 2 → ℚ_[p])) ∈
        (steinbergPhiNModule p α L₂).filtration 1 := by
      rw [← hfil 1]; refine Submodule.mem_map_of_mem ?_
      simp only [steinbergPhiNModule, show ¬((1 : ℤ) ≤ 0) by decide, ↓reduceIte]
      exact Submodule.subset_span (Set.mem_singleton _)
    simp only [steinbergPhiNModule, show ¬((1 : ℤ) ≤ 0) by decide, ↓reduceIte,
      Submodule.mem_span_singleton, LinearMap.baseChange_tmul] at hmem
    obtain ⟨d, hd⟩ := hmem
    have hlid := congrArg (TensorProduct.lid ℚ_[p] (Fin 2 → ℚ_[p])) hd
    simp only [map_smul, TensorProduct.lid_tmul, one_smul, LinearEquiv.coe_coe] at hlid
    rw [hf_vec] at hlid
    have hd0 : d = c := by simpa using congr_fun hlid 0
    have hd1 : d * L₂ = c * L₁ := by simpa using congr_fun hlid 1
    rw [hd0] at hd1; exact (mul_left_cancel₀ hc0 hd1).symm
  · rintro rfl
    exact ⟨LinearEquiv.refl ℚ_[p] _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ by
      rw [LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id, Submodule.map_id]⟩

private noncomputable def badSteinbergPhiNModule (α : ℚ_[p]ˣ) :
    FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (Fin 2 → ℚ_[p]) where
  frobenius := (steinbergPhiNModule p α 0).frobenius
  monodromy := (steinbergPhiNModule p α 0).monodromy
  filtration := fun i ↦
    if i ≤ 0 then ⊤
    else if i = 1 then Submodule.span ℚ_[p] {(1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (![0, 1] : Fin 2 → ℚ_[p])}
    else ⊥
  monodromy_nilpotent := (steinbergPhiNModule p α 0).monodromy_nilpotent
  monodromy_frobenius := (steinbergPhiNModule p α 0).monodromy_frobenius
  filtration_exhaustiveSeparatedDecreasing :=
    ⟨fun i j hij ↦ by
      dsimp only; split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega,
     top_unique (le_iSup_of_le 0 (by simp)), bot_unique (iInf_le_of_le 2 (by simp))⟩

private lemma badSteinbergPhiNModule_filtration (α : ℚ_[p]ˣ) (i : ℤ) :
    (badSteinbergPhiNModule p α).filtration i =
      if i ≤ 0 then ⊤
      else if i = 1 then Submodule.span ℚ_[p] {(1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (![0, 1] : Fin 2 → ℚ_[p])}
      else ⊥ := rfl

private lemma badSteinbergPhiNModule_hodgeEndpoint (α : ℚ_[p]ˣ) :
    (badSteinbergPhiNModule p α).hodgeEndpoint = 1 := by
  rw [FilteredPhiNModule.hodgeEndpoint_def, hodgeEndpoint_unit_step p _
    (badSteinbergPhiNModule p α).filtration_exhaustiveSeparatedDecreasing.antitone
    (fun i hi ↦ by simp only [badSteinbergPhiNModule_filtration, hi, ↓reduceIte])
    (fun i hi ↦ by
      simp only [badSteinbergPhiNModule_filtration, show ¬(i ≤ 0) by omega,
        show i ≠ 1 by omega, ↓reduceIte])]
  have hne : ((1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (![0, 1] : Fin 2 → ℚ_[p])) ≠ 0 := fun h0 ↦ by
    have h1 : (![0, 1] : Fin 2 → ℚ_[p]) = 0 := by
      simpa using congrArg (TensorProduct.lid ℚ_[p] _) h0
    exact one_ne_zero (congr_fun h1 1)
  have h1 : (badSteinbergPhiNModule p α).filtration 1 =
      Submodule.span ℚ_[p] {(1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] (![0, 1] : Fin 2 → ℚ_[p])} := by
    simp only [badSteinbergPhiNModule_filtration, show ¬((1 : ℤ) ≤ 0) by decide, ↓reduceIte]
  rw [h1, finrank_span_singleton hne, Nat.cast_one]

private lemma badSteinbergPhiNModule_ker_hodgeEndpoint (α : ℚ_[p]ˣ)
    (hKst : (badSteinbergPhiNModule p α).IsPhiNStable
      (LinearMap.ker (badSteinbergPhiNModule p α).monodromy))
    (hKdim : Module.finrank ℚ_[p] (LinearMap.ker (badSteinbergPhiNModule p α).monodromy) = 1) :
    ((badSteinbergPhiNModule p α).subobject _ hKst).hodgeEndpoint = 1 := by
  let M := badSteinbergPhiNModule p α
  let Kker := LinearMap.ker M.monodromy
  have hval_lid : ∀ z : ℚ_[p] ⊗[ℚ_[p]] Kker,
      TensorProduct.lid ℚ_[p] (Fin 2 → ℚ_[p]) (Kker.subtype.baseChange ℚ_[p] z) =
        (TensorProduct.lid ℚ_[p] Kker z : Fin 2 → ℚ_[p]) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [LinearMap.baseChange_tmul]
    | add _ _ hx hy => rw [map_add, map_add, map_add, Submodule.coe_add, hx, hy]
  have hinj : Function.Injective (Kker.subtype.baseChange ℚ_[p]) := fun z₁ z₂ hz ↦
    (TensorProduct.lid ℚ_[p] Kker).injective (Subtype.ext (by rw [← hval_lid, ← hval_lid, hz]))
  have hfil1 : (M.subobject Kker hKst).filtration 1 = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    rw [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply,
      Submodule.mem_comap]
    simp only [M, badSteinbergPhiNModule_filtration, show ¬((1 : ℤ) ≤ 0) by decide, ↓reduceIte,
      Submodule.mem_span_singleton]
    have h0 : (TensorProduct.lid ℚ_[p] Kker z : Fin 2 → ℚ_[p]) 0 = 0 :=
      congr_fun (LinearMap.mem_ker.mp (TensorProduct.lid ℚ_[p] Kker z).2) 1
    refine ⟨(TensorProduct.lid ℚ_[p] Kker z : Fin 2 → ℚ_[p]) 1,
      (TensorProduct.lid ℚ_[p] (Fin 2 → ℚ_[p])).injective ?_⟩
    rw [hval_lid, map_smul, TensorProduct.lid_tmul, one_smul]
    ext i; fin_cases i <;> simp [h0]
  rw [FilteredPhiNModule.hodgeEndpoint_def, hodgeEndpoint_unit_step p _
    (M.subobject Kker hKst).filtration_exhaustiveSeparatedDecreasing.antitone
    (fun i hi ↦ by
      rw [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply]
      simp only [M, badSteinbergPhiNModule_filtration, hi, ↓reduceIte, Submodule.comap_top])
    (fun i hi ↦ by
      rw [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply]
      simp only [M, badSteinbergPhiNModule_filtration, show ¬(i ≤ 0) by omega,
        show i ≠ 1 by omega, ↓reduceIte, Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.mpr hinj),
    hfil1, finrank_top, Module.finrank_baseChange, hKdim, Nat.cast_one]

private lemma badSteinbergPhiNModule_newtonEndpoint (α : ℚ_[p]ˣ)
    (hα : (α : ℚ_[p]).valuation = 0) :
    (badSteinbergPhiNModule p α).newtonEndpoint Padic.addValuation = 1 := by
  rw [FilteredPhiNModule.newtonEndpoint_def]
  exact (FilteredPhiNModule.newtonEndpoint_def (steinbergPhiNModule p α 0)
    Padic.addValuation).symm.trans (steinbergPhiNModule_newtonEndpoint p α 0 hα)

private lemma badSteinbergPhiNModule_ker_newtonEndpoint (α : ℚ_[p]ˣ)
    (hα : (α : ℚ_[p]).valuation = 0)
    (hKst : (badSteinbergPhiNModule p α).IsPhiNStable
      (LinearMap.ker (badSteinbergPhiNModule p α).monodromy))
    (hKdim : Module.finrank ℚ_[p] (LinearMap.ker (badSteinbergPhiNModule p α).monodromy) = 1) :
    ((badSteinbergPhiNModule p α).subobject _ hKst).newtonEndpoint Padic.addValuation = 0 :=
  ker_newtonEndpoint_eq_zero p α 0 hα (badSteinbergPhiNModule p α) rfl rfl hKst rfl hKdim

/-- **Sharpness counterexample**: setting $\mathrm{Fil}^1 = \ker N$ preserves $t_N = t_H = 1$
globally but violates weak admissibility on $\ker N$ ($t_H(\ker N) = 1 > 0 = t_N(\ker N)$). -/
theorem steinbergPhiNModule_badFiltration_not_weaklyAdmissible (α : ℚ_[p]ˣ)
    (hα : (α : ℚ_[p]).valuation = 0) :
    ∃ M : FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (Fin 2 → ℚ_[p]),
      M.monodromy ≠ 0 ∧ M.newtonEndpoint Padic.addValuation = M.hodgeEndpoint ∧
      ¬ M.IsWeaklyAdmissible Padic.addValuation := by
  refine ⟨badSteinbergPhiNModule p α, (steinbergPhiNModule_monodromy_props p α 0).1,
    (badSteinbergPhiNModule_newtonEndpoint p α hα).trans
      (badSteinbergPhiNModule_hodgeEndpoint p α).symm, fun hwa ↦ ?_⟩
  have hKst : (badSteinbergPhiNModule p α).IsPhiNStable
      (LinearMap.ker (badSteinbergPhiNModule p α).monodromy) :=
    ⟨fun x hx ↦ by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [(badSteinbergPhiNModule p α).monodromy_frobenius, hx, map_zero, smul_zero],
     fun x hx ↦ by rw [LinearMap.mem_ker] at hx ⊢; rw [hx, map_zero]⟩
  have hKdim :
      Module.finrank ℚ_[p] (LinearMap.ker (badSteinbergPhiNModule p α).monodromy) = 1 := by
    have hker : LinearMap.ker (badSteinbergPhiNModule p α).monodromy =
        Submodule.span ℚ_[p] {(![0, 1] : Fin 2 → ℚ_[p])} := by
      ext v; simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hv
        have hv0 : v 0 = 0 := congr_fun hv 1
        exact ⟨v 1, funext fun i ↦ by fin_cases i <;> [simpa using hv0.symm; simp]⟩
      · rintro ⟨_, h⟩
        subst h
        rw [map_smul, show (badSteinbergPhiNModule p α).monodromy ![0, 1] = 0 by
          ext i; fin_cases i <;> rfl, smul_zero]
    rw [hker]; exact finrank_span_singleton (fun h ↦ one_ne_zero (congr_fun h 1))
  have hle := hwa.2 _ hKst
  rw [badSteinbergPhiNModule_ker_hodgeEndpoint p α hKst hKdim,
    badSteinbergPhiNModule_ker_newtonEndpoint p α hα hKst hKdim] at hle
  exact absurd hle (by decide)

end SteinbergFilteredPhiNModule

/-! ### 3. Closed $0$-Binder Ground Realizations at $p = 3$ and $p = 5$ -/

section GroundRealizations

/-- Concrete $p$-adic unramified norm character $\nu_p(\mathrm{Frob}^k) = p^{-k}$. -/
@[expose] noncomputable def padicNormChar (p : ℕ) [hp : Fact p.Prime] :
    Multiplicative ℤ →* ℚ_[p]ˣ :=
  ⟨⟨fun z ↦ (Units.mk0 (p : ℚ_[p])⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero))) ^
      (Multiplicative.toAdd z), by simp⟩, fun _ _ ↦ by simp [zpow_add]⟩

/-- Value of `padicNormChar p` on the geometric Frobenius generator $\mathrm{Frob} = 1$. -/
@[simp] theorem padicNormChar_ofAdd_one (p : ℕ) [Fact p.Prime] :
    (padicNormChar p (Multiplicative.ofAdd (1 : ℤ)) : ℚ_[p]) = (p : ℚ_[p])⁻¹ := by
  simp [padicNormChar]

/-- Concrete unramified quadratic character $\psi_\varepsilon(\mathrm{Frob}^k) = \varepsilon^k$. -/
@[expose] noncomputable def signUnramChar (p : ℕ) [Fact p.Prime] (ε : ℤˣ) :
    Multiplicative ℤ →* ℚ_[p]ˣ :=
  ⟨⟨fun z ↦ (Units.map (Int.castRingHom ℚ_[p]).toMonoidHom ε) ^ (Multiplicative.toAdd z),
      by simp⟩, fun _ _ ↦ by simp [zpow_add]⟩

/-- Value of `signUnramChar p ε` on the geometric Frobenius generator $\mathrm{Frob} = 1$. -/
@[simp] theorem signUnramChar_ofAdd_one (p : ℕ) [Fact p.Prime] (ε : ℤˣ) :
    (signUnramChar p ε (Multiplicative.ofAdd (1 : ℤ)) : ℚ_[p]) = ((ε : ℤ) : ℚ_[p]) := by
  simp [signUnramChar]

/-- Concrete split multiplicative curve over $\mathbb{Q}_3$: $y^2 + xy = x^3 + 3$
($c_4 = 1$, $\Delta = -3891 = -3 \cdot 1297$, Kodaira type $I_1$, $v_3(q_E) = 1$). -/
@[expose] noncomputable def splitMultCurveP3 : WeierstrassCurve ℚ_[3] := ⟨1, 0, 0, 0, 3⟩

/-- Concrete nonsplit multiplicative curve over $\mathbb{Q}_3$: $y^2 + xy = x^3 + x^2 + 3$
($c_4 = 25$, $\Delta = -4263 = -3 \cdot 1421$, Kodaira type $I_1$, $v_3(q_E) = 1$). -/
@[expose] noncomputable def nonsplitMultCurveP3 : WeierstrassCurve ℚ_[3] := ⟨1, 1, 0, 0, 3⟩

private lemma p3_curve_props (W : WeierstrassCurve ℚ_[3]) (a₂ c4Val discQ : ℤ)
    (hW : W = ⟨1, (a₂ : ℚ_[3]), 0, 0, 3⟩)
    (hc4 : (⟨1, (a₂ : ℤ_[3]), 0, 0, 3⟩ : WeierstrassCurve ℤ_[3]).c₄ = (c4Val : ℤ_[3]))
    (hΔ : (⟨1, (a₂ : ℤ_[3]), 0, 0, 3⟩ : WeierstrassCurve ℤ_[3]).Δ = ((discQ * 3 : ℤ) : ℤ_[3]))
    (hc4_ndvd : ¬((3 : ℤ) ∣ c4Val)) (hQ_ndvd : ¬((3 : ℤ) ∣ discQ)) :
    ∃ (_ : W.IsElliptic) (_ : W.IsMinimal ℤ_[3]),
      W.HasMultiplicativeReduction ℤ_[3] ∧ minimalDiscVal ℤ_[3] W = 1 := by
  subst hW
  let W : WeierstrassCurve ℚ_[3] := ⟨1, (a₂ : ℚ_[3]), 0, 0, 3⟩
  let I : WeierstrassCurve ℤ_[3] := ⟨1, (a₂ : ℤ_[3]), 0, 0, 3⟩
  have hbase : W = I⁄ℚ_[3] := by
    ext <;> simp [I, W, WeierstrassCurve.baseChange]; rfl
  have hQ0 : discQ ≠ 0 := fun h0 ↦ hQ_ndvd (h0 ▸ dvd_zero _)
  have hΔne : I.Δ ≠ 0 := fun h0 ↦ by
    rw [hΔ] at h0; have := (PadicInt.intCast_eq (discQ * 3) 0).mp h0; omega
  have hE : W.IsElliptic := by
    rw [hbase]
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    change (I.map (algebraMap ℤ_[3] ℚ_[3])).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[3] ℚ_[3])).mpr hΔne
  have _ : W.IsIntegral ℤ_[3] := ⟨⟨I, hbase⟩⟩
  have hIeq : W.integralModel ℤ_[3] = I :=
    WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[3] ℚ_[3])
      ((baseChange_integralModel_eq ℤ_[3] W).trans hbase)
  have hc4_ord : dvrOrder ℤ_[3] W.c₄ = 0 := by
    rw [← integralModel_c₄_eq ℤ_[3] W, hIeq]
    exact (dvrOrder_eq_zero_iff ℤ_[3]).mpr ⟨((isUnit_intCast_padicInt_iff 3).mpr hc4_ndvd).unit,
      by rw [hc4]; rfl⟩
  have hmin : W.IsMinimal ℤ_[3] := isMinimal_of_dvrOrder_c₄_lt_four ℤ_[3] W
    (by rw [hc4_ord]; exact WithTop.coe_lt_coe.mpr (by decide))
  have hΔval : natAddVal ℤ_[3] I.Δ = 1 := by
    rw [hΔ, natAddVal_padicInt_intCast 3 (by omega), padicValInt.mul hQ0 (by decide),
      padicValInt.eq_zero_of_not_dvd hQ_ndvd,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, padicValInt.self (by decide), zero_add]
  have hΔord : dvrOrder ℤ_[3] W.Δ = (1 : ℤ) := by
    rw [← integralModel_Δ_eq ℤ_[3] W, hIeq,
      dvrOrder_algebraMap_of_ne_zero ℤ_[3] (K := ℚ_[3]) hΔne, hΔval]; rfl
  exact ⟨hE, hmin, (hasMultiplicativeReduction_iff_dvrOrder ℤ_[3] W).mpr
    ⟨by rw [hΔord]; exact WithTop.coe_lt_coe.mpr (by decide), hc4_ord⟩,
    by rw [minimalDiscVal_eq_of_isMinimal ℤ_[3] W, hIeq, hΔval]⟩

/-- **Closed $0$-binder ground realization at $p = 3$**: realizes a monodromy graph of node
thickness $2$ with component group $\mathbb{Z}/2\mathbb{Z}$, concrete split and nonsplit
multiplicative curves over $\mathbb{Q}_3$ with Néron–Tate parameters $\|q_E\|_3 < 1$ and
$v_3(q_E) = 1$, a non-split Weil–Deligne Steinberg isomorphism, and a weakly admissible
$B_{\mathrm{st}}$ filtered $(\varphi, N)$-module over $\mathbb{Q}_3$. -/
theorem steinbergTateRealization_p3 :
    (∃ (G : MonodromyGraph (Fin 2)) (γ : G.characterLattice) (hγ : γ ≠ 0),
      (G.nodeThickness γ hγ : ℕ) = 2 ∧
      Nonempty ((ℤ ⧸ AddSubgroup.zmultiples (G.monodromyPairing γ γ)) ≃+ ZMod 2) ∧
      ‖(tateParamOfThickness 3 (G.nodeThickness γ hγ) 1 : ℚ_[3])‖ = (3 : ℝ) ^ (-(2 : ℤ)) ∧
      ‖(tateParamOfThickness 3 (G.nodeThickness γ hγ) 1 : ℚ_[3])‖ < 1) ∧
    (∃ (_ : splitMultCurveP3.IsElliptic) (_ : splitMultCurveP3.IsMinimal ℤ_[3])
        (hmult : splitMultCurveP3.HasMultiplicativeReduction ℤ_[3]),
      splitMultCurveP3.HasSplitMultiplicativeReduction ℤ_[3] ∧
      (neronTateParam 3 splitMultCurveP3 hmult : ℚ_[3]).valuation = 1 ∧
      ‖(neronTateParam 3 splitMultCurveP3 hmult : ℚ_[3])‖ < 1) ∧
    (∃ (_ : nonsplitMultCurveP3.IsElliptic) (_ : nonsplitMultCurveP3.IsMinimal ℤ_[3])
        (hmult : nonsplitMultCurveP3.HasMultiplicativeReduction ℤ_[3]),
      ¬ nonsplitMultCurveP3.HasSplitMultiplicativeReduction ℤ_[3] ∧
      (neronTateParam 3 nonsplitMultCurveP3 hmult : ℚ_[3]).valuation = 1 ∧
      ‖(neronTateParam 3 nonsplitMultCurveP3 hmult : ℚ_[3])‖ < 1) ∧
    ((twistedSteinbergCoord ℚ_[3] (padicNormChar 3) (signUnramChar 3 (-1))).monodromy ≠ 0 ∧
      Nonempty (WDIso (twistedSteinbergWDRep ℚ_[3] (padicNormChar 3) (signUnramChar 3 (-1)))
        (twistedSteinbergCoord ℚ_[3] (padicNormChar 3) (signUnramChar 3 (-1))))) ∧
    ((steinbergPhiNModule 3 (-1) (1 : ℚ_[3])).monodromy ≠ 0 ∧
      (∀ x, (steinbergPhiNModule 3 (-1) (1 : ℚ_[3])).monodromy
        ((steinbergPhiNModule 3 (-1) (1 : ℚ_[3])).frobenius x) =
        (3 : ℚ_[3]) • (steinbergPhiNModule 3 (-1) (1 : ℚ_[3])).frobenius
          ((steinbergPhiNModule 3 (-1) (1 : ℚ_[3])).monodromy x)) ∧
      (steinbergPhiNModule 3 (-1) (1 : ℚ_[3])).IsWeaklyAdmissible Padic.addValuation) := by
  let G : MonodromyGraph (Fin 2) := ⟨fun _ ↦ 1⟩
  let γ : G.characterLattice :=
    ⟨![1, -1], by change ∑ i : Fin 2, (![1, -1] : Fin 2 → ℤ) i = 0; rw [Fin.sum_univ_two]; norm_num⟩
  have hγ : γ ≠ 0 := fun h ↦ one_ne_zero (congr_fun (congrArg Subtype.val h) 0)
  have hthick : (G.nodeThickness γ hγ : ℕ) = 2 := by
    have : ((G.nodeThickness γ hγ : ℕ) : ℤ) = 2 := by
      rw [G.coe_nodeThickness γ hγ, G.monodromyPairing_apply, Fin.sum_univ_two]; norm_num [G, γ]
    exact_mod_cast this
  have h2res : (2 : ResidueField ℤ_[3]) ≠ 0 := by
    rw [← map_ofNat (IsLocalRing.residue ℤ_[3]) 2, ne_eq, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact isUnit_two_padicInt 3 (by decide)
  have h3res : IsLocalRing.residue ℤ_[3] 3 = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr (by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact mt (isUnit_intCast_padicInt_iff 3 (z := 3)).mp (by omega))
  obtain ⟨hE1, hmin1, hmult1, hmd1⟩ := p3_curve_props splitMultCurveP3 0 1 (-1297)
    (by ext <;> simp [splitMultCurveP3])
    (by simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄])
    (by simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num) (by omega) (by omega)
  have hsplit1 : splitMultCurveP3.HasSplitMultiplicativeReduction ℤ_[3] := by
    have _ : splitMultCurveP3.IsElliptic := hE1
    have _ : splitMultCurveP3.IsMinimal ℤ_[3] := hmin1
    have _ : splitMultCurveP3.HasMultiplicativeReduction ℤ_[3] := hmult1
    have hI : splitMultCurveP3.integralModel ℤ_[3] = ⟨1, 0, 0, 0, 3⟩ :=
      WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[3] ℚ_[3])
        ((baseChange_integralModel_eq ℤ_[3] splitMultCurveP3).trans (by
          ext <;> simp [splitMultCurveP3]; rfl))
    rw [hasSplitMultiplicativeReduction_iff_isSquare ℤ_[3] splitMultCurveP3 h2res]
    refine ⟨1, ?_⟩
    simp only [WeierstrassCurve.reduction, hI, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆,
      show (⟨1, 0, 0, 0, 3⟩ : WeierstrassCurve ℤ_[3]).c₄ = 1 by
        simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄],
      show (⟨1, 0, 0, 0, 3⟩ : WeierstrassCurve ℤ_[3]).c₆ = (-2593 : ℤ_[3]) by
        simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆]; norm_num,
      show (-2593 : ℤ_[3]) = -(1 : ℤ_[3]) - 3 * 864 by norm_num,
      map_sub, map_neg, map_one, map_mul, h3res, zero_mul, sub_zero, neg_neg, div_one, mul_one]
  obtain ⟨hE2, hmin2, hmult2, hmd2⟩ := p3_curve_props nonsplitMultCurveP3 1 25 (-1421)
    (by ext <;> simp [nonsplitMultCurveP3])
    (by simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num)
    (by simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num) (by omega) (by omega)
  have hnonsplit2 : ¬ nonsplitMultCurveP3.HasSplitMultiplicativeReduction ℤ_[3] := by
    have _ : nonsplitMultCurveP3.IsElliptic := hE2
    have _ : nonsplitMultCurveP3.IsMinimal ℤ_[3] := hmin2
    have _ : nonsplitMultCurveP3.HasMultiplicativeReduction ℤ_[3] := hmult2
    have hI : nonsplitMultCurveP3.integralModel ℤ_[3] = ⟨1, 1, 0, 0, 3⟩ :=
      WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[3] ℚ_[3])
        ((baseChange_integralModel_eq ℤ_[3] nonsplitMultCurveP3).trans (by
          ext <;> simp [nonsplitMultCurveP3]; rfl))
    rw [hasSplitMultiplicativeReduction_iff_isSquare ℤ_[3] nonsplitMultCurveP3 h2res]
    rintro ⟨s, hs⟩
    simp only [WeierstrassCurve.reduction, hI, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆,
      show (⟨1, 1, 0, 0, 3⟩ : WeierstrassCurve ℤ_[3]).c₄ = (25 : ℤ_[3]) by
        simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num,
      show (⟨1, 1, 0, 0, 3⟩ : WeierstrassCurve ℤ_[3]).c₆ = (-2717 : ℤ_[3]) by
        simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆]; norm_num,
      show (25 : ℤ_[3]) = 1 + 3 * 8 by norm_num,
      show (-2717 : ℤ_[3]) = 1 + 3 * (-906) by norm_num,
      map_add, map_one, map_mul, h3res, zero_mul, add_zero, div_one] at hs
    have hz := congrArg (PadicInt.residueField (p := 3)) hs
    simp only [map_neg, map_one, map_mul] at hz
    exact (by decide : ∀ x : ZMod 3, (-1 : ZMod 3) ≠ x * x) _ hz
  have hval_neg1 : ((-1 : ℚ_[3]ˣ) : ℚ_[3]).valuation = 0 := by
    have h1 := Padic.norm_eq_zpow_neg_valuation (by norm_num : (-1 : ℚ_[3]) ≠ 0)
    rw [norm_neg, norm_one] at h1
    have h0 := StrictMono.injective (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3))
      (h1.symm.trans (zpow_zero (3 : ℝ)).symm)
    simpa using neg_eq_zero.mp h0
  refine ⟨⟨G, γ, hγ, hthick,
      ⟨(G.componentGroupEquivZMod γ hγ).trans (ZMod.ringEquivCongr hthick).toAddEquiv⟩,
      by rw [norm_tateParamOfThickness, hthick]; norm_num,
      norm_tateParamOfThickness_lt_one 3 _ 1⟩,
    ⟨hE1, hmin1, hmult1, hsplit1,
      by rw [(valuation_neronTateParam_eq_minimalDiscVal 3 _ hmult1).1, hmd1]; rfl,
      norm_neronTateParam_lt_one 3 _ hmult1⟩,
    ⟨hE2, hmin2, hmult2, hnonsplit2,
      by rw [(valuation_neronTateParam_eq_minimalDiscVal 3 _ hmult2).1, hmd2]; rfl,
      norm_neronTateParam_lt_one 3 _ hmult2⟩,
    ⟨(twistedSteinbergCoord_monodromy_ne_zero (ν := padicNormChar 3) (signUnramChar 3 (-1))).1,
      ⟨twistedSteinbergTensorIso ℚ_[3] (padicNormChar 3) (signUnramChar 3 (-1))⟩⟩,
    ⟨(steinbergPhiNModule_monodromy_props 3 (-1) 1).1,
      (steinbergPhiNModule_monodromy_props 3 (-1) 1).2.2,
      steinbergPhiNModule_isWeaklyAdmissible 3 (-1) 1 hval_neg1⟩⟩

/-- **Closed $0$-binder ground realization at $p = 5$**: connects directly to
`KodairaFiberType.realization_I1_split_p5` (split $I_1$, $v_5(q_E) = 1$) and
`KodairaFiberType.realization_I2_nonsplit_p5` (nonsplit $I_2$, $v_5(q_E) = 2$), together with a
monodromy graph of node thickness $5$ ($e = (2, 3)$, component group $\mathbb{Z}/5\mathbb{Z}$),
Weil–Deligne Steinberg isomorphism, and weakly admissible $B_{\mathrm{st}}$ module over
$\mathbb{Q}_5$. -/
theorem steinbergTateRealization_p5 :
    (∃ (G : MonodromyGraph (Fin 2)) (γ : G.characterLattice) (hγ : γ ≠ 0),
      (G.nodeThickness γ hγ : ℕ) = 5 ∧
      Nonempty ((ℤ ⧸ AddSubgroup.zmultiples (G.monodromyPairing γ γ)) ≃+ ZMod 5) ∧
      ‖(tateParamOfThickness 5 (G.nodeThickness γ hγ) 1 : ℚ_[5])‖ = (5 : ℝ) ^ (-(5 : ℤ)) ∧
      ‖(tateParamOfThickness 5 (G.nodeThickness γ hγ) 1 : ℚ_[5])‖ < 1) ∧
    (let E₁ := (shortWeierstrass (-2 : ℤ_[5]) (1 : ℤ_[5]))⁄ℚ_[5]
      ∃ (_ : E₁.IsElliptic) (_ : E₁.IsMinimal ℤ_[5]) (hmult : E₁.HasMultiplicativeReduction ℤ_[5]),
        E₁.HasSplitMultiplicativeReduction ℤ_[5] ∧
        (neronTateParam 5 E₁ hmult : ℚ_[5]).valuation = 1 ∧
        ‖(neronTateParam 5 E₁ hmult : ℚ_[5])‖ < 1) ∧
    (let E₂ := (shortWeierstrass (2 : ℤ_[5]) (3 : ℤ_[5]))⁄ℚ_[5]
      ∃ (_ : E₂.IsElliptic) (_ : E₂.IsMinimal ℤ_[5]) (hmult : E₂.HasMultiplicativeReduction ℤ_[5]),
        ¬ E₂.HasSplitMultiplicativeReduction ℤ_[5] ∧
        (neronTateParam 5 E₂ hmult : ℚ_[5]).valuation = 2 ∧
        ‖(neronTateParam 5 E₂ hmult : ℚ_[5])‖ < 1) ∧
    ((twistedSteinbergCoord ℚ_[5] (padicNormChar 5) (signUnramChar 5 1)).monodromy ≠ 0 ∧
      Nonempty (WDIso (twistedSteinbergWDRep ℚ_[5] (padicNormChar 5) (signUnramChar 5 1))
        (twistedSteinbergCoord ℚ_[5] (padicNormChar 5) (signUnramChar 5 1)))) ∧
    ((steinbergPhiNModule 5 1 (2 : ℚ_[5])).monodromy ≠ 0 ∧
      (∀ x, (steinbergPhiNModule 5 1 (2 : ℚ_[5])).monodromy
        ((steinbergPhiNModule 5 1 (2 : ℚ_[5])).frobenius x) =
        (5 : ℚ_[5]) • (steinbergPhiNModule 5 1 (2 : ℚ_[5])).frobenius
          ((steinbergPhiNModule 5 1 (2 : ℚ_[5])).monodromy x)) ∧
      (steinbergPhiNModule 5 1 (2 : ℚ_[5])).IsWeaklyAdmissible Padic.addValuation) := by
  let G : MonodromyGraph (Fin 2) := ⟨![2, 3]⟩
  let γ : G.characterLattice :=
    ⟨![1, -1], by change ∑ i : Fin 2, (![1, -1] : Fin 2 → ℤ) i = 0; rw [Fin.sum_univ_two]; norm_num⟩
  have hγ : γ ≠ 0 := fun h ↦ one_ne_zero (congr_fun (congrArg Subtype.val h) 0)
  have hthick : (G.nodeThickness γ hγ : ℕ) = 5 := by
    have : ((G.nodeThickness γ hγ : ℕ) : ℤ) = 5 := by
      rw [G.coe_nodeThickness γ hγ, G.monodromyPairing_apply, Fin.sum_univ_two]; norm_num [G, γ]
    exact_mod_cast this
  obtain ⟨⟨hE₁, hmin₁, hT₁, hnat₁, _⟩, hsplit₁⟩ := realization_I1_split_p5
  obtain ⟨⟨hE₂, hmin₂, hT₂, hnat₂, _⟩, hnonsplit₂⟩ := realization_I2_nonsplit_p5
  push_cast at hE₁ hmin₁ hT₁ hnat₁ hE₂ hmin₂ hT₂ hnat₂
  have h2 := isUnit_two_padicInt 5 (by decide); have h3 := isUnit_three_padicInt 5 (by decide)
  have hmult₁ :
      ((shortWeierstrass (-2 : ℤ_[5]) (1 : ℤ_[5]))⁄ℚ_[5]).HasMultiplicativeReduction ℤ_[5] :=
    (tameKodairaType_eq_In_iff ℤ_[5] (K := ℚ_[5]) h2 h3 (-2 : ℤ_[5]) (1 : ℤ_[5])).mp ⟨1, hT₁⟩
  have hmult₂ :
      ((shortWeierstrass (2 : ℤ_[5]) (3 : ℤ_[5]))⁄ℚ_[5]).HasMultiplicativeReduction ℤ_[5] :=
    (tameKodairaType_eq_In_iff ℤ_[5] (K := ℚ_[5]) h2 h3 (2 : ℤ_[5]) (3 : ℤ_[5])).mp ⟨2, hT₂⟩
  refine ⟨⟨G, γ, hγ, hthick,
      ⟨(G.componentGroupEquivZMod γ hγ).trans (ZMod.ringEquivCongr hthick).toAddEquiv⟩,
      by rw [norm_tateParamOfThickness, hthick]; norm_num,
      norm_tateParamOfThickness_lt_one 5 _ 1⟩,
    ⟨hE₁, hmin₁, hmult₁, hsplit₁,
      by rw [(valuation_neronTateParam_eq_minimalDiscVal 5 _ hmult₁).1,
        minimalDiscVal_eq_of_isMinimal, integralModel_baseChange_R]
         exact congrArg (Nat.cast (R := ℤ)) hnat₁,
      norm_neronTateParam_lt_one 5 _ hmult₁⟩,
    ⟨hE₂, hmin₂, hmult₂, hnonsplit₂,
      by rw [(valuation_neronTateParam_eq_minimalDiscVal 5 _ hmult₂).1,
        minimalDiscVal_eq_of_isMinimal, integralModel_baseChange_R]
         exact congrArg (Nat.cast (R := ℤ)) hnat₂,
      norm_neronTateParam_lt_one 5 _ hmult₂⟩,
    ⟨(twistedSteinbergCoord_monodromy_ne_zero (ν := padicNormChar 5) (signUnramChar 5 1)).1,
      ⟨twistedSteinbergTensorIso ℚ_[5] (padicNormChar 5) (signUnramChar 5 1)⟩⟩,
    ⟨(steinbergPhiNModule_monodromy_props 5 1 2).1,
      (steinbergPhiNModule_monodromy_props 5 1 2).2.2,
      steinbergPhiNModule_isWeaklyAdmissible 5 1 2 (by simp)⟩⟩

end GroundRealizations

end PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves
