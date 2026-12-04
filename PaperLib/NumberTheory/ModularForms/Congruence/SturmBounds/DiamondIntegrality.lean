module

public import PaperLib.NumberTheory.ModularForms.Congruence.RatInt
public import TauCeti.NumberTheory.ModularForms.DiamondOperators

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Span.IntegralDescent
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diamond
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence
import TauCeti.NumberTheory.ModularForms.Integral.BoundedDenominators
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.MulDiscriminant
import TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
import TauCeti.NumberTheory.ModularForms.Newforms.Fields
import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# Rationality and Integrality of Diamond Operators via Hecke-Dirichlet Pigeonhole

This module proves unconditionally that the diamond operators $\langle d \rangle$ on
$S_k(\Gamma_1(N))$ and $M_k(\Gamma_1(N))$ ($k \in \mathbb{Z}$, $N \ge 1$) preserve rational,
integral, and $\ell$-integral $q$-expansions at $\infty$:

1. **Number-field containment from level-raised newforms**: every cusp form $H \in S_k(\Gamma_1(N))$
   ($k \ge 2$) with algebraic $q$-expansion coefficients at $\infty$ has all diamond translates
   $\langle u \rangle H$ ($u \in (\mathbb{Z}/N\mathbb{Z})^\times$) taking $q$-expansion coefficients
   in a single finite-dimensional number field $K / \mathbb{Q}$.
2. **Hecke-Dirichlet pigeonhole congruence**: for any $\mathbb{Z}$-finite subring $R \subseteq
   \mathbb{C}$, the lattice $L_R \subseteq S_k(\Gamma_1(N))$ of cusp forms whose diamond translates
   all have coefficients in $R$ is finitely generated over $\mathbb{Z}$ (by Sturm's bound) and
   stable under $T_p$ for all primes $p$ when $k \ge 1$. Applying Dirichlet's theorem on primes
   $p \equiv d \pmod{N}$ and the pigeonhole principle on $L_R / q L_R$ yields two large primes
   $p_1 < p_2$ with $T_{p_1} H - T_{p_2} H \in q L_R$. Reading off the $(p_1 n_0)$-th Fourier
   coefficient isolates $p_1^{k - 1} a_{n_0}(\langle d \rangle H)$ modulo $q R$ up to coefficients
   of $H$.
3. **Discriminant weight shifting and arithmetic consequences**: multiplying by $\Delta \in
   S_{12}(\mathrm{SL}_2(\mathbb{Z}))$ extends rationality, $\mathbb{Z}$-integrality, and
   $\mathbb{Z}_{(\ell)}$-integrality preservation from $k \ge 2$ to all integer weights $k \in
   \mathbb{Z}$ on $S_k(\Gamma_1(N))$ and $M_k(\Gamma_1(N))$.

## Main declarations

- `CuspForm.exists_rat_qExpansion_coeff_diamondOpCusp`
- `CuspForm.exists_int_qExpansion_coeff_diamondOpCusp`
- `CuspForm.qExpansion_coeff_diamondOpCusp_mem_ratIntAtPrimeSubring`
- `ModularForm.qExpansion_coeff_diamondOp_mem_of_cuspForm`
- `ModularForm.exists_int_qExpansion_coeff_diamondOp`
-/

@[expose] public section

open UpperHalfPlane hiding I
open Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2
open scoped MatrixGroups ModularForm PowerSeries

namespace CuspForm

section Helpers

private lemma diamondOpCusp_comp_eq_mul {N : ℕ} {k : ℤ} (u₁ u₂ : (ZMod N)ˣ)
    (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    TauCeti.diamondOpCusp k u₁ (TauCeti.diamondOpCusp k u₂ g) =
      TauCeti.diamondOpCusp k (u₁ * u₂) g := by
  rw [TauCeti.diamondOpCusp_mul, LinearMap.comp_apply]

private noncomputable def qExpCoeffCuspₗ (N : ℕ) (k : ℤ) (n : ℕ) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp
    ((TauCeti.ModularForm.qExpansionLinearMap one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N) k).comp CuspForm.toModularFormₗ)

private lemma qExpCoeffCuspₗ_apply {N : ℕ} {k : ℤ} (n : ℕ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    qExpCoeffCuspₗ N k n f = (qExpansion 1 f).coeff n := by
  simp only [qExpCoeffCuspₗ, LinearMap.coe_comp, Function.comp_apply,
    TauCeti.ModularForm.qExpansionLinearMap_apply]
  rfl

private lemma qExpansion_zero_cuspForm_coeff {N : ℕ} {k : ℤ} (n : ℕ) :
    (qExpansion 1 (0 : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff n = 0 := by
  rw [← qExpCoeffCuspₗ_apply, map_zero]

private lemma qExpansion_add_cuspForm_coeff {N : ℕ} {k : ℤ}
    (f₁ f₂ : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 ((f₁ + f₂ : CuspForm ((Gamma1 N).map (mapGL ℝ)) k))).coeff n =
      (qExpansion 1 f₁).coeff n + (qExpansion 1 f₂).coeff n := by
  rw [← qExpCoeffCuspₗ_apply, map_add, qExpCoeffCuspₗ_apply, qExpCoeffCuspₗ_apply]

private lemma qExpansion_smul_cuspForm_coeff {N : ℕ} {k : ℤ} (c : ℂ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 ((c • f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k))).coeff n =
      c * (qExpansion 1 f).coeff n := by
  rw [← qExpCoeffCuspₗ_apply, map_smul, qExpCoeffCuspₗ_apply, smul_eq_mul]

private lemma qExpansion_nsmul_cuspForm_coeff {N : ℕ} {k : ℤ} (m : ℕ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 ((m • f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k))).coeff n =
      m • (qExpansion 1 f).coeff n := by
  rw [← qExpCoeffCuspₗ_apply, map_nsmul, qExpCoeffCuspₗ_apply]

private lemma qExpansion_zsmul_cuspForm_coeff {N : ℕ} {k : ℤ} (c : ℤ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 ((c • f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k))).coeff n =
      c • (qExpansion 1 f).coeff n := by
  rw [← qExpCoeffCuspₗ_apply, map_zsmul, qExpCoeffCuspₗ_apply]

private def nsmulSubmodule (M : Type*) [AddCommGroup M] (q : ℕ) : Submodule ℤ M :=
  LinearMap.range ((q : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))

private lemma finite_quotient_nsmul_of_moduleFinite {M : Type*} [AddCommGroup M]
    [Module.Finite ℤ M] {q : ℕ} (hq : 0 < q) :
    Finite (M ⧸ nsmulSubmodule M q) := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := M)
  let φ : (s → Fin q) → M ⧸ nsmulSubmodule M q := fun c ↦
    Submodule.Quotient.mk (∑ x : s, ((c x : ℕ) : ℤ) • (x : M))
  refine Finite.of_surjective φ ?_
  intro y
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hm : m ∈ Submodule.span ℤ (s : Set M) := by
    rw [hs]
    exact Submodule.mem_top
  obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.mp hm
  have hqZ : (0 : ℤ) < q := Nat.cast_pos.mpr hq
  let c : s → Fin q := fun x ↦
    ⟨(f x % (q : ℤ)).toNat, by
      have hlt : f x % (q : ℤ) < q := Int.emod_lt_of_pos (f x) hqZ
      have hnn : 0 ≤ f x % (q : ℤ) := Int.emod_nonneg (f x) hqZ.ne'
      omega⟩
  refine ⟨c, ?_⟩
  rw [Submodule.Quotient.eq]
  have hdiff :
      (∑ x : s, ((c x : ℕ) : ℤ) • (x : M)) - ∑ x ∈ s, f x • x =
        (q : ℤ) • ∑ x ∈ s, (-(f x / (q : ℤ))) • x := by
    rw [← s.sum_coe_sort (fun x ↦ f x • x), ← s.sum_coe_sort (fun x ↦ (-(f x / (q : ℤ))) • x),
      ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hnn : 0 ≤ f x % (q : ℤ) := Int.emod_nonneg (f x) hqZ.ne'
    have hcast : ((c x : ℕ) : ℤ) = f x % (q : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv := Int.emod_def (f x) (q : ℤ)
    have hcoef : ((c x : ℕ) : ℤ) - f x = (q : ℤ) * (-(f x / (q : ℤ))) := by
      rw [hcast, hdiv]
      ring
    rw [← sub_smul, hcoef, mul_smul]
  rw [hdiff]
  exact ⟨∑ x ∈ s, (-(f x / (q : ℤ))) • x, rfl⟩

private noncomputable def diamondIntegralLattice (R : Subring ℂ) (N : ℕ) (k : ℤ) :
    Submodule ℤ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) where
  carrier := {g | ∀ (u : (ZMod N)ˣ) (n : ℕ),
    (qExpansion 1 (TauCeti.diamondOpCusp k u g)).coeff n ∈ R}
  zero_mem' u n := by
    rw [map_zero, qExpansion_zero_cuspForm_coeff]
    exact R.zero_mem
  add_mem' {f₁ f₂} h₁ h₂ u n := by
    rw [map_add, qExpansion_add_cuspForm_coeff]
    exact R.add_mem (h₁ u n) (h₂ u n)
  smul_mem' c f hf u n := by
    rw [map_zsmul, qExpansion_zsmul_cuspForm_coeff]
    exact R.zsmul_mem (hf u n) c

private lemma moduleFinite_diamondIntegralLattice (R : Subring ℂ) [Module.Finite ℤ R]
    (N : ℕ) [NeZero N] (k : ℤ) :
    Module.Finite ℤ (diamondIntegralLattice R N k) := by
  let B := ModularForm.sturmLength ((Gamma1 N).map (mapGL ℝ)) k
  have hw : ((Gamma1 N).map (mapGL ℝ)).strictWidthInfty = 1 :=
    strictWidthInfty_Gamma1 N
  let trunc : diamondIntegralLattice R N k →ₗ[ℤ] Fin B → R :=
    { toFun := fun g i ↦
        ⟨(qExpansion 1 g.1).coeff i, by
          have h := g.2 1 i
          rwa [TauCeti.diamondOpCusp_one, LinearMap.id_apply] at h⟩
      map_add' := fun f g ↦ by
        ext i
        exact qExpansion_add_cuspForm_coeff f.1 g.1 i
      map_smul' := fun c f ↦ by
        ext i
        exact qExpansion_zsmul_cuspForm_coeff c f.1 i }
  refine Module.Finite.of_injective trunc ?_
  intro f g hfg
  apply Subtype.ext
  apply CuspForm.toModularFormₗ_injective
  refine ModularForm.eq_of_coeff_eq_of_lt_sturmLength _ _ fun i hi ↦ ?_
  have hi' := congrArg (fun v : Fin B → R ↦ (v ⟨i, hi⟩ : ℂ)) hfg
  dsimp only [trunc, LinearMap.coe_mk, AddHom.coe_mk] at hi'
  rwa [hw, CuspForm.toModularFormₗ_eq_coe, CuspForm.toModularFormₗ_eq_coe]

private lemma heckeTCuspNat_mem_diamondIntegralLattice {R : Subring ℂ} {N p : ℕ} [NeZero N]
    {k : ℤ} (hk : 1 ≤ k) (hp : p.Prime)
    {g : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hg : g ∈ diamondIntegralLattice R N k) :
    heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) g ∈ diamondIntegralLattice R N k := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  intro u m
  have hcomm : TauCeti.diamondOpCusp k u (heckeTCuspNat k p g) =
      heckeTCuspNat k p (TauCeti.diamondOpCusp k u g) :=
    (DFunLike.congr_fun (commute_heckeTCuspNat_diamondOpCusp k p u).eq g).symm
  rw [hcomm, heckeTCuspNat_def,
    qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime k hp]
  refine R.add_mem (hg u (p * m)) ?_
  split_ifs with hpm
  · by_cases hpN : Nat.Coprime p N
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hk)
      rw [hj, zpow_natCast, TauCeti.diamondOpCuspNat_of_coprime k hpN,
        diamondOpCusp_comp_eq_mul]
      exact R.mul_mem (R.pow_mem (natCast_mem R p) j)
        (hg (ZMod.unitOfCoprime p hpN * u) (m / p))
    · rw [TauCeti.diamondOpCuspNat_of_not_coprime k hpN, LinearMap.zero_apply,
        qExpansion_zero_cuspForm_coeff, mul_zero]
      exact R.zero_mem
  · exact R.zero_mem

private lemma exists_primes_hecke_congr_of_mem_diamondIntegralLattice
    {R : Subring ℂ} [Module.Finite ℤ R] {N : ℕ} [NeZero N] {k : ℤ} (hk : 1 ≤ k)
    (d : (ZMod N)ˣ) {q n₀ : ℕ} (hq : 0 < q) (hn₀ : 1 ≤ n₀)
    {H : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hH : H ∈ diamondIntegralLattice R N k) :
    ∃ (p₁ p₂ j : ℕ) (r : ℂ),
      q < p₁ ∧ p₁ < p₂ ∧ p₁.Prime ∧ p₂.Prime ∧ k - 1 = (j : ℤ) ∧ r ∈ R ∧
        (qExpansion 1 H).coeff (p₁ * (p₁ * n₀)) -
          (qExpansion 1 H).coeff (p₂ * (p₁ * n₀)) +
            (p₁ : ℂ) ^ j * (qExpansion 1 (TauCeti.diamondOpCusp k d H)).coeff n₀ =
          (q : ℂ) * r := by
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hk)
  let step (B : ℕ) : {p : ℕ // B < p ∧ p.Prime ∧ (p : ZMod N) = (d : ZMod N)} :=
    ⟨(Nat.forall_exists_prime_gt_and_eq_mod d.isUnit B).choose,
      (Nat.forall_exists_prime_gt_and_eq_mod d.isUnit B).choose_spec⟩
  let seq : ℕ → ℕ := fun i ↦ Nat.rec (step (max q n₀)).1 (fun _ prev ↦ (step prev).1) i
  have hseq_lt_succ (i : ℕ) : seq i < seq (i + 1) := (step (seq i)).2.1
  have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ hseq_lt_succ
  have hseq_gt (i : ℕ) : max q n₀ < seq i := by
    cases i with
    | zero => exact (step (max q n₀)).2.1
    | succ i => exact (step (max q n₀)).2.1.trans (hseq_mono (Nat.zero_lt_succ i))
  have hseq_prime (i : ℕ) : (seq i).Prime := by
    cases i with
    | zero => exact (step (max q n₀)).2.2.1
    | succ i => exact (step (seq i)).2.2.1
  have hseq_mod (i : ℕ) : Nat.cast (R := ZMod N) (seq i) = (d : ZMod N) := by
    cases i with
    | zero => exact (step (max q n₀)).2.2.2
    | succ i => exact (step (seq i)).2.2.2
  let L := diamondIntegralLattice R N k
  have _ : Module.Finite ℤ L := moduleFinite_diamondIntegralLattice R N k
  have _ : Finite (L ⧸ nsmulSubmodule L q) := finite_quotient_nsmul_of_moduleFinite hq
  let Φ : ℕ → L ⧸ nsmulSubmodule L q := fun i ↦
    Submodule.Quotient.mk
      ⟨heckeTCuspNat k (seq i) (_hn := ⟨(hseq_prime i).ne_zero⟩) H,
        heckeTCuspNat_mem_diamondIntegralLattice hk (hseq_prime i) hH⟩
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite Φ
  obtain ⟨i₁, i₂, hi_lt, hΦ_eq⟩ : ∃ i₁ i₂ : ℕ, i₁ < i₂ ∧ Φ i₁ = Φ i₂ := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ⟨a, b, hlt, hab_eq⟩
    · exact absurd rfl hab_ne
    · exact ⟨b, a, hgt, hab_eq.symm⟩
  let p₁ := seq i₁
  let p₂ := seq i₂
  have hp₁ : p₁.Prime := hseq_prime i₁
  have hp₂ : p₂.Prime := hseq_prime i₂
  let T₁ := heckeTCuspNat k p₁ (_hn := ⟨hp₁.ne_zero⟩) H
  let T₂ := heckeTCuspNat k p₂ (_hn := ⟨hp₂.ne_zero⟩) H
  have hp₁_lt_p₂ : p₁ < p₂ := hseq_mono hi_lt
  have hq_lt_p₁ : q < p₁ := (le_max_left q n₀).trans_lt (hseq_gt i₁)
  have hn₀_lt_p₁ : n₀ < p₁ := (le_max_right q n₀).trans_lt (hseq_gt i₁)
  rw [Submodule.Quotient.eq] at hΦ_eq
  obtain ⟨w, hw_eq⟩ := hΦ_eq
  have hw_val : T₁ - T₂ = q • w.1 := by
    have hval := (congrArg Subtype.val hw_eq).symm
    simpa only [Submodule.coe_sub, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.coe_smul_of_tower, natCast_zsmul] using hval
  let m := p₁ * n₀
  have hp₁_mod : Nat.cast (R := ZMod N) p₁ = (d : ZMod N) := hseq_mod i₁
  have hp₁N : Nat.Coprime p₁ N := by
    rw [← ZMod.isUnit_iff_coprime]
    rw [hp₁_mod]
    exact d.isUnit
  have hunit : ZMod.unitOfCoprime p₁ hp₁N = d := by
    apply Units.ext
    simpa only [ZMod.coe_unitOfCoprime] using hp₁_mod
  have hp₂_not_dvd_m : ¬ p₂ ∣ m := by
    intro hdvd
    rcases hp₂.dvd_mul.mp hdvd with hd₁ | hd₀
    · exact Nat.not_lt.mpr (Nat.le_of_dvd hp₁.pos hd₁) hp₁_lt_p₂
    · exact Nat.not_lt.mpr (Nat.le_of_dvd hn₀ hd₀) (hn₀_lt_p₁.trans hp₁_lt_p₂)
  have hT₁ :
      (qExpansion 1 T₁).coeff m =
        (qExpansion 1 H).coeff (p₁ * m) +
          Nat.cast (R := ℂ) p₁ ^ j * (qExpansion 1 (TauCeti.diamondOpCusp k d H)).coeff n₀ := by
    have hT₁_def : T₁ = heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N p₁) H :=
      DFunLike.congr_fun (@heckeTCuspNat_def N _ k p₁ ⟨hp₁.ne_zero⟩) H
    rw [hT₁_def, qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime k hp₁ H m,
      ite_eq_left (dvd_mul_right p₁ n₀), hj, zpow_natCast,
      TauCeti.diamondOpCuspNat_of_coprime k hp₁N, hunit,
      Nat.mul_div_cancel_left n₀ hp₁.pos]
  have hT₂ :
      (qExpansion 1 T₂).coeff m =
        (qExpansion 1 H).coeff (p₂ * m) := by
    have hT₂_def : T₂ = heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N p₂) H :=
      DFunLike.congr_fun (@heckeTCuspNat_def N _ k p₂ ⟨hp₂.ne_zero⟩) H
    rw [hT₂_def, qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime k hp₂ H m,
      ite_eq_right hp₂_not_dvd_m, add_zero]
  have hsub_coeff :
      (qExpansion 1 ((T₁ - T₂ : CuspForm ((Gamma1 N).map (mapGL ℝ)) k))).coeff m =
        (qExpansion 1 T₁).coeff m - (qExpansion 1 T₂).coeff m := by
    rw [← qExpCoeffCuspₗ_apply, map_sub, qExpCoeffCuspₗ_apply, qExpCoeffCuspₗ_apply]
  have hqw_coeff :
      (qExpansion 1 ((q • w.1 : CuspForm ((Gamma1 N).map (mapGL ℝ)) k))).coeff m =
        (q : ℂ) * (qExpansion 1 w.1).coeff m := by
    rw [qExpansion_nsmul_cuspForm_coeff, nsmul_eq_mul]
  have hr_mem : (qExpansion 1 w.1).coeff m ∈ R := by
    have hm' := w.2 1 m
    rwa [TauCeti.diamondOpCusp_one, LinearMap.id_apply] at hm'
  refine ⟨p₁, p₂, j, (qExpansion 1 w.1).coeff m, hq_lt_p₁, hp₁_lt_p₂, hp₁, hp₂, hj, hr_mem, ?_⟩
  have hce := congrArg (fun F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k ↦
    (qExpansion 1 F).coeff m) hw_val
  rw [hsub_coeff, hT₁, hT₂, hqw_coeff] at hce
  dsimp only [m] at hce
  linear_combination hce

private lemma exists_numberField_qExpansion_coeff_diamondOpCusp {N : ℕ} [NeZero N] {k : ℤ}
    (hk : 2 ≤ k) (H : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hH : ∀ n : ℕ, IsAlgebraic ℚ ((qExpansion 1 H).coeff n)) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      ∀ (u : (ZMod N)ˣ) (n : ℕ),
        (qExpansion 1 (TauCeti.diamondOpCusp k u H)).coeff n ∈ K := by
  let S : Set (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
    {F | ∃ (M t : ℕ) (_ : NeZero M) (_ : NeZero t) (h : t * M ∣ N) (g : Newform M k),
      TauCeti.CuspForm.levelRaise t
        (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd h) g.toCuspForm = F}
  have hHS : H ∈ Submodule.span ℂ S := by
    have htop := Newform.span_levelRaise_eq_top N k
    change H ∈ Submodule.span ℂ S
    rw [htop]
    exact Submodule.mem_top
  let A := algebraicClosure ℚ ℂ
  have _ : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hw : ((Gamma1 N).map (mapGL ℝ)).strictWidthInfty = 1 :=
    strictWidthInfty_Gamma1 N
  let T : CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ]
      Fin (ModularForm.sturmLength ((Gamma1 N).map (mapGL ℝ)) k) → ℂ :=
    (ModularForm.sturmCoeffsₗ k).comp CuspForm.toModularFormₗ
  have hT_apply (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
      (i : Fin (ModularForm.sturmLength ((Gamma1 N).map (mapGL ℝ)) k)) :
      T F i = (qExpansion 1 F).coeff i := by
    dsimp only [T, LinearMap.comp_apply]
    rw [ModularForm.sturmCoeffsₗ_apply, hw]
    rfl
  have hA {x : ℂ} (hx : IsAlgebraic ℚ x) : x ∈ (algebraMap A ℂ).range :=
    ⟨⟨x, mem_algebraicClosure_iff.mpr hx⟩, rfl⟩
  have hTH : T H ∈ Submodule.span A (T '' S) := by
    refine TauCeti.mem_span_of_mem_span_of_forall_apply_mem_range ?_
      (fun i ↦ hT_apply H i ▸ hA (hH i))
      (Submodule.apply_mem_span_image_of_mem_span T hHS)
    rintro _ ⟨F, ⟨M, t, _, _, h, g, rfl⟩, rfl⟩ i
    rw [hT_apply,
      TauCeti.CuspForm.qExpansion_levelRaise_coeff (TauCeti.one_mem_strictPeriods_Gamma1_map M)]
    split_ifs
    · exact hA (g.isIntegral_qExpansion_coeff hk _).tower_top.isAlgebraic
    · exact hA isAlgebraic_zero
  have hspan :
      ∀ v ∈ Submodule.span A (T '' S),
        ∃ F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k, T F = v ∧
          ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
            ∀ (u : (ZMod N)ˣ) (n : ℕ),
              (qExpansion 1 (TauCeti.diamondOpCusp k u F)).coeff n ∈ K := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨_, ⟨M, t, _, _, h, g, rfl⟩, rfl⟩ := hv
      let F := TauCeti.CuspForm.levelRaise t
        (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd h) g.toCuspForm
      let K := TauCeti.CoefficientField g
      have hKfin : FiniteDimensional ℚ K :=
        (TauCeti.numberField_CoefficientField g hk).to_finiteDimensional
      refine ⟨F, rfl, K, hKfin, fun u n ↦ ?_⟩
      have hchar :
          F ∈ TauCeti.cuspFormCharSpace k
            (g.χ.comp (ZMod.unitsMap ((Dvd.intro_left t rfl).trans h))) :=
        TauCeti.CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd h g.χ g.mem_charSpace
      rw [TauCeti.diamondOpCusp_apply_of_mem_cuspFormCharSpace k _ u hchar,
        qExpansion_smul_cuspForm_coeff, MonoidHom.comp_apply]
      refine K.mul_mem (TauCeti.char_mem_CoefficientField g _) ?_
      rw [TauCeti.CuspForm.qExpansion_levelRaise_coeff
        (TauCeti.one_mem_strictPeriods_Gamma1_map M)]
      split_ifs with htn
      · rcases Nat.eq_zero_or_pos (n / t) with h0 | hpos
        · rw [h0, CuspFormClass.qExpansion_coeff_zero g.toCuspForm one_pos
            (TauCeti.one_mem_strictPeriods_Gamma1_map M)]
          exact K.zero_mem
        · exact TauCeti.coeff_mem_CoefficientField g ⟨n / t, hpos⟩
      · exact K.zero_mem
    | zero =>
      refine ⟨0, map_zero T, ⊥, inferInstance, fun u n ↦ ?_⟩
      rw [map_zero, qExpansion_zero_cuspForm_coeff]
      exact zero_mem _
    | add v₁ v₂ _ _ ih₁ ih₂ =>
      obtain ⟨F₁, rfl, K₁, _, hF₁⟩ := ih₁
      obtain ⟨F₂, rfl, K₂, _, hF₂⟩ := ih₂
      refine ⟨F₁ + F₂, map_add T F₁ F₂, (K₁ ⊔ K₂ : IntermediateField ℚ ℂ),
        IntermediateField.finiteDimensional_sup K₁ K₂, fun u n ↦ ?_⟩
      rw [map_add, qExpansion_add_cuspForm_coeff]
      exact add_mem (IsConcreteLE.le_iff.mp le_sup_left (hF₁ u n))
        (IsConcreteLE.le_iff.mp le_sup_right (hF₂ u n))
    | smul c v _ ih =>
      obtain ⟨F, rfl, K, _, hF⟩ := ih
      let cC : ℂ := algebraMap A ℂ c
      have hc_alg : IsAlgebraic ℚ cC := mem_algebraicClosure_iff.mp c.2
      have hc_int : IsIntegral ℚ cC := hc_alg.isIntegral
      let Kc : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({cC} : Set ℂ)
      have _ : FiniteDimensional ℚ Kc :=
        IntermediateField.finiteDimensional_adjoin fun x hx ↦ by
          rw [Set.mem_singleton_iff.mp hx]
          exact hc_int
      refine ⟨cC • F, by rw [map_smul, algebraMap_smul], (K ⊔ Kc : IntermediateField ℚ ℂ),
        IntermediateField.finiteDimensional_sup K Kc, fun u n ↦ ?_⟩
      rw [map_smul, qExpansion_smul_cuspForm_coeff]
      have hc_mem : cC ∈ (K ⊔ Kc : IntermediateField ℚ ℂ) :=
        IsConcreteLE.le_iff.mp le_sup_right
          (IntermediateField.subset_adjoin ℚ ({cC} : Set ℂ) (Set.mem_singleton cC))
      exact mul_mem hc_mem (IsConcreteLE.le_iff.mp le_sup_left (hF u n))
  obtain ⟨F, hTF, K, hKfin, hFK⟩ := hspan _ hTH
  have hFH : F = H := by
    apply CuspForm.toModularFormₗ_injective
    exact ModularForm.sturmCoeffsₗ_injective hTF
  subst hFH
  exact ⟨K, hKfin, hFK⟩

private lemma exists_pow_mul_coprime {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, m ≠ 0 → ∃ a b : ℕ, m = p ^ a * b ∧ Nat.Coprime p b := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hd : p ∣ m
    · obtain ⟨m', rfl⟩ := hd
      have hm'_ne : m' ≠ 0 := right_ne_zero_of_mul hm
      have hm'_lt : m' < p * m' :=
        lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm'_ne) hp.one_lt
      obtain ⟨a, b, rfl, hcop⟩ := ih m' hm'_lt hm'_ne
      refine ⟨a + 1, b, ?_, hcop⟩
      rw [pow_succ', mul_assoc]
    · refine ⟨0, m, ?_, hp.coprime_iff_not_dvd.mpr hd⟩
      rw [pow_zero, one_mul]

private noncomputable def gamma1DiscriminantMod (N : ℕ) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) 12 :=
  ModularForm.restrict (Subgroup.map_le_range _ _)
    (CuspForm.toModularFormₗ CuspForm.discriminant)

private noncomputable def gamma1DiscriminantCusp (N : ℕ) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) 12 :=
  CuspForm.restrict (Subgroup.map_le_range _ _) CuspForm.discriminant

private lemma coe_gamma1DiscriminantMod (N : ℕ) :
    ⇑(gamma1DiscriminantMod N) = ModularForm.discriminant := by
  ext τ
  simp [gamma1DiscriminantMod, ModularForm.coe_restrict, CuspForm.coe_discriminant]

private lemma coe_gamma1DiscriminantCusp (N : ℕ) :
    ⇑(gamma1DiscriminantCusp N) = ModularForm.discriminant := by
  ext τ
  simp [gamma1DiscriminantCusp, CuspForm.coe_restrict, CuspForm.coe_discriminant]

private lemma qExpansion_mulModularForm_gamma1DiscriminantMod {N : ℕ} [NeZero N] {k : ℤ}
    (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    qExpansion 1 (F.mulModularForm (gamma1DiscriminantMod N)) =
      qExpansion 1 F * qExpansion 1 ModularForm.discriminant := by
  rw [CuspForm.coe_mulModularForm,
    ModularForm.qExpansion_mul_coe one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)
      F (gamma1DiscriminantMod N),
    coe_gamma1DiscriminantMod]

private lemma qExpansion_gamma1DiscriminantCusp_mulModularForm {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    qExpansion 1 ((gamma1DiscriminantCusp N).mulModularForm f) =
      qExpansion 1 f * qExpansion 1 ModularForm.discriminant := by
  have hmul : ⇑((gamma1DiscriminantCusp N).mulModularForm f) =
      ⇑f * ⇑(gamma1DiscriminantMod N) := by
    ext τ
    rw [CuspForm.coe_mulModularForm, Pi.mul_apply, Pi.mul_apply,
      coe_gamma1DiscriminantCusp, coe_gamma1DiscriminantMod, mul_comm]
  rw [hmul, ModularForm.qExpansion_mul_coe one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)
    f (gamma1DiscriminantMod N), coe_gamma1DiscriminantMod]

private lemma diamondOpCusp_mulModularForm_gamma1DiscriminantMod {N : ℕ} {k : ℤ}
    (d : (ZMod N)ˣ) (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    TauCeti.diamondOpCusp (k + 12) d (F.mulModularForm (gamma1DiscriminantMod N)) =
      (TauCeti.diamondOpCusp k d F).mulModularForm (gamma1DiscriminantMod N) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := N) d
  apply DFunLike.coe_injective
  rw [TauCeti.coe_diamondOpCusp (k + 12) d g hg, CuspForm.coe_mulModularForm,
    CuspForm.coe_mulModularForm, TauCeti.coe_diamondOpCusp k d g hg,
    coe_gamma1DiscriminantMod]
  change (⇑F * ModularForm.discriminant) ∣[k + 12] (g : SL(2, ℤ)) =
    (⇑F ∣[k] (g : SL(2, ℤ))) * ModularForm.discriminant
  rw [ModularForm.mul_slash_SL2, ModularForm.discriminant_slash]

private lemma diamondOpCusp_gamma1DiscriminantCusp_mulModularForm {N : ℕ} {k : ℤ}
    (d : (ZMod N)ˣ) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    TauCeti.diamondOpCusp (12 + k) d ((gamma1DiscriminantCusp N).mulModularForm f) =
      (gamma1DiscriminantCusp N).mulModularForm (TauCeti.diamondOp k d f) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := N) d
  apply DFunLike.coe_injective
  rw [TauCeti.coe_diamondOpCusp (12 + k) d g hg, CuspForm.coe_mulModularForm,
    CuspForm.coe_mulModularForm, TauCeti.coe_diamondOp k d g hg,
    coe_gamma1DiscriminantCusp]
  change (ModularForm.discriminant * ⇑f) ∣[(12 : ℤ) + k] (g : SL(2, ℤ)) =
    ModularForm.discriminant * (⇑f ∣[k] (g : SL(2, ℤ)))
  rw [ModularForm.mul_slash_SL2, ModularForm.discriminant_slash]

private lemma forall_coeff_mul_discriminant_mem_iff (R : Subring ℂ) (F : ℂ⟦X⟧) :
    (∀ n : ℕ, (F * qExpansion 1 ModularForm.discriminant).coeff n ∈ R) ↔
      ∀ n : ℕ, F.coeff n ∈ R := by
  have hDR (i : ℕ) : (qExpansion 1 ModularForm.discriminant).coeff i ∈ R := by
    obtain ⟨z, hz⟩ := TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast i
    rw [hz]
    exact intCast_mem R z
  constructor
  · intro hFD n
    exact PowerSeries.coeff_mem_of_coeff_mul_mem (m := 1)
      (fun i hi ↦ by
        simpa [Nat.lt_one_iff.mp hi] using TauCeti.ModularForm.discriminant_qExpansion_coeff_zero)
      ModularForm.discriminant_qExpansion_coeff_one hDR hFD n
  · intro hF n
    rw [PowerSeries.coeff_mul]
    exact R.sum_mem fun p _ ↦ R.mul_mem (hF p.1) (hDR p.2)

private lemma exists_rat_qExpansion_coeff_diamondOpCusp_of_two_le {N : ℕ} [NeZero N] {k : ℤ}
    (hk : 2 ≤ k) (d : (ZMod N)ˣ) (H : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hH : ∀ n : ℕ, ∃ r : ℚ, (qExpansion 1 H).coeff n = r) :
    ∀ n : ℕ, ∃ r : ℚ, (qExpansion 1 (TauCeti.diamondOpCusp k d H)).coeff n = r := by
  have hH_alg (n : ℕ) : IsAlgebraic ℚ ((qExpansion 1 H).coeff n) := by
    obtain ⟨r, hr⟩ := hH n
    rw [hr]
    exact isAlgebraic_algebraMap r
  obtain ⟨K, hKfin, hHK⟩ := exists_numberField_qExpansion_coeff_diamondOpCusp hk H hH_alg
  let _ : NumberField K := ⟨⟩
  have h_alg_u (u : (ZMod N)ˣ) (n : ℕ) :
      IsAlgebraic ℚ ((qExpansion 1 (TauCeti.diamondOpCusp k u H)).coeff n) := by
    let xK : K := ⟨(qExpansion 1 (TauCeti.diamondOpCusp k u H)).coeff n, hHK u n⟩
    have hxK : IsAlgebraic ℚ xK := Algebra.IsAlgebraic.isAlgebraic xK
    exact hxK.algHom K.val
  choose Du hDu_ne hDu_int using fun u : (ZMod N)ˣ ↦
    CuspForm.exists_integral_multiple_qExpansion_coeff (TauCeti.diamondOpCusp k u H) (h_alg_u u)
  obtain ⟨D₀, hD₀_ne, hD₀_int⟩ := CuspForm.exists_nsmul_qExpansion_coeff_eq_intCast H hH
  let D : ℕ := D₀ * ∏ u : (ZMod N)ˣ, Du u
  have hD_ne : D ≠ 0 :=
    mul_ne_zero hD₀_ne (Finset.prod_ne_zero_iff.mpr fun u _ ↦ hDu_ne u)
  let H' : CuspForm ((Gamma1 N).map (mapGL ℝ)) k := D • H
  have hH'_Z (n : ℕ) : ∃ z : ℤ, (qExpansion 1 H').coeff n = z := by
    obtain ⟨z₀, hz₀⟩ := hD₀_int n
    refine ⟨(∏ u : (ZMod N)ˣ, Du u : ℕ) * z₀, ?_⟩
    dsimp only [H']
    rw [qExpansion_nsmul_cuspForm_coeff, show D = (∏ u : (ZMod N)ˣ, Du u) * D₀ by
      dsimp only [D]
      rw [mul_comm], mul_smul, hz₀]
    simp only [Int.cast_mul, Int.cast_natCast, nsmul_eq_mul]
  let O := NumberField.RingOfIntegers K
  have _ : Module.Finite ℤ O := Module.IsNoetherian.finite ℤ O
  let ψ : O →+* ℂ := K.val.toRingHom.comp (algebraMap O K)
  have hψ_inj : Function.Injective ψ :=
    K.val.injective.comp (IsIntegralClosure.algebraMap_injective O ℤ K)
  let R : Subring ℂ := ψ.range
  let ψₗ : O →ₗ[ℤ] R :=
    { toFun := fun x ↦ ⟨ψ x, ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (map_add ψ x y)
      map_smul' := fun c x ↦ Subtype.ext (by simp) }
  have _ : Module.Finite ℤ R :=
    Module.Finite.of_surjective ψₗ fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩
  have hH'_mem : H' ∈ diamondIntegralLattice R N k := by
    intro u n
    have hdvd : Du u ∣ D :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem Du (Finset.mem_univ u)) D₀
    obtain ⟨m, hm⟩ := hdvd
    have hint_C : IsIntegral ℤ ((qExpansion 1 (TauCeti.diamondOpCusp k u H')).coeff n) := by
      dsimp only [H']
      rw [map_nsmul, qExpansion_nsmul_cuspForm_coeff, hm, mul_comm (Du u) m, mul_smul]
      exact (hDu_int u n).nsmul m
    have hmem_K : (qExpansion 1 (TauCeti.diamondOpCusp k u H')).coeff n ∈ K := by
      dsimp only [H']
      rw [map_nsmul, qExpansion_nsmul_cuspForm_coeff]
      exact K.nsmul_mem (hHK u n) D
    let xK : K := ⟨(qExpansion 1 (TauCeti.diamondOpCusp k u H')).coeff n, hmem_K⟩
    have hxK_int : IsIntegral ℤ xK :=
      (isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective).mp hint_C
    exact ⟨⟨xK, hxK_int⟩, rfl⟩
  suffices hH'_rat : ∀ n : ℕ,
      ∃ r : ℚ, (qExpansion 1 (TauCeti.diamondOpCusp k d H')).coeff n = r by
    intro n
    obtain ⟨r, hr⟩ := hH'_rat n
    refine ⟨r / (D : ℚ), ?_⟩
    have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_ne
    have hmul : (D : ℂ) * (qExpansion 1 (TauCeti.diamondOpCusp k d H)).coeff n = (r : ℂ) := by
      rw [← hr]
      dsimp only [H']
      rw [map_nsmul, qExpansion_nsmul_cuspForm_coeff, nsmul_eq_mul]
    rw [Rat.cast_div, Rat.cast_natCast, eq_div_iff hDC, mul_comm]
    exact hmul
  intro n₀
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
  · refine ⟨0, ?_⟩
    rw [CuspFormClass.qExpansion_coeff_zero _ one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N), Rat.cast_zero]
  by_contra hnot_rat
  obtain ⟨x₀, hx₀⟩ := hH'_mem d n₀
  let W : Submodule ℚ K := Submodule.span ℚ ({(1 : K)} : Set K)
  have hx₀_not_W : (algebraMap O K x₀) ∉ W := by
    intro hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    apply hnot_rat
    refine ⟨r, ?_⟩
    rw [← hx₀]
    change K.val (algebraMap O K x₀) = (r : ℂ)
    rw [← hr, Algebra.smul_def, mul_one, K.val.commutes r]
    simp
  have hmk_ne : W.mkQ (algebraMap O K x₀) ≠ 0 := by
    rw [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]
    exact hx₀_not_W
  let b := Module.Basis.ofVectorSpace ℚ (K ⧸ W)
  have hrepr_ne : b.repr (W.mkQ (algebraMap O K x₀)) ≠ 0 :=
    b.repr.map_eq_zero_iff.not.mpr hmk_ne
  obtain ⟨idx, hidx⟩ := DFunLike.ne_iff.mp hrepr_ne
  let φ : K →ₗ[ℚ] ℚ := (b.coord idx).comp W.mkQ
  have hφ_one : φ 1 = 0 := by
    dsimp only [φ, LinearMap.comp_apply]
    have h1W : (1 : K) ∈ W := Submodule.subset_span (Set.mem_singleton 1)
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr h1W, map_zero]
  have hφ_x₀ : φ (algebraMap O K x₀) ≠ 0 := by
    dsimp only [φ, LinearMap.comp_apply, Module.Basis.coord_apply]
    exact hidx
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := O)
  let Nφ : ℕ := ∏ g ∈ s, (φ (algebraMap O K g)).den
  have hNφ_ne : Nφ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun g _ ↦ (φ (algebraMap O K g)).den_nz
  have hNφ_int (y : O) : ∃ z : ℤ, (Nφ : ℚ) * φ (algebraMap O K y) = z := by
    have hy : y ∈ Submodule.span ℤ (s : Set O) := by
      rw [hs]
      exact Submodule.mem_top
    obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.mp hy
    have hterm (g : O) (hg : g ∈ s) :
        ∃ zg : ℤ, (Nφ : ℚ) * φ (algebraMap O K g) = zg := by
      obtain ⟨mg, hmg⟩ := Finset.dvd_prod_of_mem (fun x : O ↦ (φ (algebraMap O K x)).den) hg
      refine ⟨(mg : ℤ) * (φ (algebraMap O K g)).num, ?_⟩
      dsimp only [Nφ]
      rw [hmg, Nat.cast_mul, mul_comm ((φ (algebraMap O K g)).den : ℚ) (mg : ℚ), mul_assoc,
        mul_comm ((φ (algebraMap O K g)).den : ℚ), Rat.mul_den_eq_num]
      push_cast
      rfl
    choose zf hzf using hterm
    refine ⟨∑ g ∈ s.attach, c g.1 * zf g.1 g.2, ?_⟩
    rw [map_sum, map_sum, Finset.mul_sum, ← s.sum_attach]
    push_cast
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change (Nφ : ℚ) * φ (algebraMap O K (c g.1 • g.1)) = (c g.1 : ℚ) * (zf g.1 g.2 : ℚ)
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, mul_left_comm, hzf g.1 g.2]
  obtain ⟨z₀, hz₀⟩ := hNφ_int x₀
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hz₀
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hNφ_ne) hφ_x₀ hz₀
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (z₀.natAbs + 1)
  have hq_gt : z₀.natAbs < q := Nat.lt_of_succ_le hq_ge
  obtain ⟨p₁, p₂, j, r, hq_lt_p₁, -, hp₁_prime, -, -, ⟨yr, rfl⟩, hcong⟩ :=
    exists_primes_hecke_congr_of_mem_diamondIntegralLattice
      (by omega : 1 ≤ k) d hq_prime.pos hn₀ hH'_mem
  obtain ⟨z₁, hz₁⟩ := hH'_Z (p₁ * (p₁ * n₀))
  obtain ⟨z₂, hz₂⟩ := hH'_Z (p₂ * (p₁ * n₀))
  rw [hz₁, hz₂, ← hx₀] at hcong
  have hO_eq :
      ((z₁ - z₂ : ℤ) : O) + ((p₁ ^ j : ℕ) : O) * x₀ = (q : O) * yr := by
    apply hψ_inj
    simpa [map_add, map_sub, map_mul, map_intCast, map_natCast, map_pow] using hcong
  obtain ⟨zr, hzr⟩ := hNφ_int yr
  have hφ_eq :
      ((p₁ ^ j : ℕ) : ℚ) * (z₀ : ℚ) = (q : ℚ) * (zr : ℚ) := by
    have hK_eq := congrArg (algebraMap O K) hO_eq
    simp only [map_add, map_mul, map_intCast, map_natCast] at hK_eq
    have hlin := congrArg (fun x : K ↦ (Nφ : ℚ) * φ x) hK_eq
    have hφ_int : φ ((z₁ - z₂ : ℤ) : K) = 0 := by
      rw [← zsmul_one (z₁ - z₂ : ℤ), map_zsmul, hφ_one, smul_zero]
    have hφ_p₁ :
        φ (((p₁ ^ j : ℕ) : K) * algebraMap O K x₀) =
          ((p₁ ^ j : ℕ) : ℚ) * φ (algebraMap O K x₀) := by
      rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    have hφ_q :
        φ ((q : K) * algebraMap O K yr) = (q : ℚ) * φ (algebraMap O K yr) := by
      rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    rw [map_add, hφ_int, zero_add, hφ_p₁, hφ_q] at hlin
    calc
      ((p₁ ^ j : ℕ) : ℚ) * (z₀ : ℚ) =
          (Nφ : ℚ) * (((p₁ ^ j : ℕ) : ℚ) * φ (algebraMap O K x₀)) := by
        rw [← hz₀]
        ring
      _ = (Nφ : ℚ) * ((q : ℚ) * φ (algebraMap O K yr)) := hlin
      _ = (q : ℚ) * (zr : ℚ) := by
        rw [← hzr]
        ring
  have hZ_eq : ((p₁ ^ j : ℕ) : ℤ) * z₀ = (q : ℤ) * zr :=
    Int.cast_injective (α := ℚ) (by simpa using hφ_eq)
  have hcop_qp₁ : Nat.Coprime q (p₁ ^ j) := by
    refine (hq_prime.coprime_iff_not_dvd.mpr ?_).pow_right j
    intro hdvd
    exact hq_lt_p₁.ne ((Nat.prime_dvd_prime_iff_eq hq_prime hp₁_prime).mp hdvd)
  have hq_dvd_z₀ : (q : ℤ) ∣ z₀ :=
    (Nat.isCoprime_iff_coprime.mpr hcop_qp₁).dvd_of_dvd_mul_left ⟨zr, hZ_eq⟩
  have hq_dvd_abs : q ∣ z₀.natAbs := Int.natCast_dvd.mp hq_dvd_z₀
  exact Nat.not_lt.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hz₀_ne) hq_dvd_abs) hq_gt

private lemma exists_int_qExpansion_coeff_diamondOpCusp_of_two_le {N : ℕ} [NeZero N] {k : ℤ}
    (hk : 2 ≤ k) (d : (ZMod N)ˣ) (G : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hG : ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 G).coeff n = z) :
    ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 (TauCeti.diamondOpCusp k d G)).coeff n = z := by
  let hasIntDenom (u : (ZMod N)ˣ) (m : ℕ) : Prop :=
    ∀ n : ℕ, ∃ z : ℤ, m • (qExpansion 1 (TauCeti.diamondOpCusp k u G)).coeff n = z
  let _ : ∀ u : (ZMod N)ˣ, DecidablePred (fun m : ℕ ↦ m ≠ 0 ∧ hasIntDenom u m) :=
    fun u ↦ Classical.decPred _
  have hex (u : (ZMod N)ˣ) : ∃ m : ℕ, m ≠ 0 ∧ hasIntDenom u m := by
    have hrat := exists_rat_qExpansion_coeff_diamondOpCusp_of_two_le hk u G fun n ↦ by
      obtain ⟨z, hz⟩ := hG n
      exact ⟨(z : ℚ), by simpa using hz⟩
    exact CuspForm.exists_nsmul_qExpansion_coeff_eq_intCast (TauCeti.diamondOpCusp k u G) hrat
  let c : (ZMod N)ˣ → ℕ := fun u ↦ Nat.find (hex u)
  have hc_ne (u : (ZMod N)ˣ) : c u ≠ 0 := (Nat.find_spec (hex u)).1
  have hc_denom (u : (ZMod N)ˣ) : hasIntDenom u (c u) := (Nat.find_spec (hex u)).2
  have hc_dvd (u : (ZMod N)ˣ) {m : ℕ} (hm : hasIntDenom u m) : c u ∣ m := by
    by_contra hndvd
    have hmod_ne : m % c u ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hmod_lt : m % c u < c u := Nat.mod_lt m (Nat.pos_of_ne_zero (hc_ne u))
    have hmod_denom : hasIntDenom u (m % c u) := by
      intro n
      obtain ⟨zm, hzm⟩ := hm n
      obtain ⟨zc, hzc⟩ := hc_denom u n
      refine ⟨zm - ((m / c u : ℕ) : ℤ) * zc, ?_⟩
      have hdiv := Nat.mod_add_div m (c u)
      have hsum :
          (m % c u) • (qExpansion 1 (TauCeti.diamondOpCusp k u G)).coeff n +
            (m / c u) • ((c u) • (qExpansion 1 (TauCeti.diamondOpCusp k u G)).coeff n) =
          m • (qExpansion 1 (TauCeti.diamondOpCusp k u G)).coeff n := by
        rw [← mul_smul, mul_comm (m / c u) (c u), ← add_smul, hdiv]
      rw [hzc, hzm] at hsum
      rw [nsmul_eq_mul, nsmul_eq_mul] at hsum
      rw [nsmul_eq_mul]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      linear_combination hsum
    exact Nat.find_min (hex u) hmod_lt ⟨hmod_ne, hmod_denom⟩
  by_contra hnot_int
  have hcd_ne_one : c d ≠ 1 := by
    intro h1
    apply hnot_int
    intro n
    obtain ⟨z, hz⟩ := hc_denom d n
    rw [h1, one_smul] at hz
    exact ⟨z, hz⟩
  let q : ℕ := (c d).minFac
  have hq_prime : q.Prime := Nat.minFac_prime hcd_ne_one
  have hq_dvd_cd : q ∣ c d := Nat.minFac_dvd (c d)
  choose e m_part hm_eq hm_cop using fun u : (ZMod N)ˣ ↦
    exists_pow_mul_coprime hq_prime (c u) (hc_ne u)
  have hed_pos : 1 ≤ e d := by
    by_contra h0
    have he0 : e d = 0 := by omega
    have hcm : c d = m_part d := by
      rw [hm_eq d, he0, pow_zero, one_mul]
    rw [hcm] at hq_dvd_cd
    exact (hq_prime.coprime_iff_not_dvd.mp (hm_cop d)) hq_dvd_cd
  let E : ℕ := Finset.univ.sup e
  have hE_pos : 1 ≤ E :=
    hed_pos.trans (Finset.le_sup (f := e) (Finset.mem_univ d))
  obtain ⟨u₀, -, hu₀_eq⟩ :=
    Finset.exists_mem_eq_sup Finset.univ ⟨d, Finset.mem_univ d⟩ e
  have heu₀ : e u₀ = E := hu₀_eq.symm
  let M : ℕ := ∏ u : (ZMod N)ˣ, m_part u
  have hqM_cop : Nat.Coprime q M :=
    Nat.coprime_prod_right_iff.mpr fun u _ ↦ hm_cop u
  let S_mult : ℕ := q ^ E * M
  let H : CuspForm ((Gamma1 N).map (mapGL ℝ)) k := S_mult • G
  let R : Subring ℂ := (Int.castRingHom ℂ).range
  let zToR : ℤ →ₗ[ℤ] R :=
    { toFun := fun z ↦ ⟨(z : ℂ), ⟨z, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (Int.cast_add x y)
      map_smul' := fun c x ↦ Subtype.ext (by simp) }
  have _ : Module.Finite ℤ R :=
    Module.Finite.of_surjective zToR fun ⟨_, z, rfl⟩ ↦ ⟨z, rfl⟩
  have hH_lat : H ∈ diamondIntegralLattice R N k := by
    intro u n
    have hcu_dvd : c u ∣ S_mult := by
      rw [hm_eq u]
      exact mul_dvd_mul
        (Nat.pow_dvd_pow q (Finset.le_sup (f := e) (Finset.mem_univ u)))
        (Finset.dvd_prod_of_mem m_part (Finset.mem_univ u))
    obtain ⟨k_u, hku⟩ := hcu_dvd
    obtain ⟨z, hz⟩ := hc_denom u n
    refine ⟨(k_u : ℤ) * z, ?_⟩
    dsimp only [H]
    rw [map_nsmul, qExpansion_nsmul_cuspForm_coeff, hku, mul_comm (c u) k_u, mul_smul, hz]
    simp [nsmul_eq_mul]
  have hH_div_q (n : ℕ) :
      ∃ z : ℤ, (qExpansion 1 H).coeff n = ((q : ℤ) * z : ℤ) := by
    obtain ⟨zG, hzG⟩ := hG n
    refine ⟨((q ^ (E - 1) * M : ℕ) : ℤ) * zG, ?_⟩
    dsimp only [H]
    rw [qExpansion_nsmul_cuspForm_coeff, hzG, nsmul_eq_mul]
    have hpow : S_mult = q * (q ^ (E - 1) * M) := by
      dsimp only [S_mult]
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hE_pos]
    rw [hpow]
    push_cast
    ring
  have hnot_all_div_q :
      ¬ ∀ n : ℕ, ∃ z : ℤ,
        (qExpansion 1 (TauCeti.diamondOpCusp k u₀ H)).coeff n = ((q : ℤ) * z : ℤ) := by
    intro hall
    have hsmaller : hasIntDenom u₀ (q ^ (E - 1) * M) := by
      intro n
      obtain ⟨z, hz⟩ := hall n
      refine ⟨z, ?_⟩
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
      have hmul :
          (q : ℂ) * ((q ^ (E - 1) * M) •
            (qExpansion 1 (TauCeti.diamondOpCusp k u₀ G)).coeff n) =
            (q : ℂ) * (z : ℂ) := by
        have hS : S_mult = q * (q ^ (E - 1) * M) := by
          dsimp only [S_mult]
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hE_pos]
        have hz' : S_mult • (qExpansion 1 (TauCeti.diamondOpCusp k u₀ G)).coeff n =
            ((q : ℤ) * z : ℤ) := by
          rw [← qExpansion_nsmul_cuspForm_coeff, ← map_nsmul]
          exact hz
        rw [hS, mul_smul, nsmul_eq_mul] at hz'
        push_cast at hz'
        exact hz'
      exact mul_left_cancel₀ hqC hmul
    have hdvd_small : c u₀ ∣ q ^ (E - 1) * M := hc_dvd u₀ hsmaller
    rw [hm_eq u₀, heu₀] at hdvd_small
    have hpow_dvd : q ^ E ∣ q ^ (E - 1) * M := dvd_of_mul_right_dvd hdvd_small
    have hpow_dvd' : q ^ E ∣ q ^ (E - 1) :=
      (hqM_cop.pow_left E).dvd_of_dvd_mul_right hpow_dvd
    have hlt_pow : q ^ (E - 1) < q ^ E :=
      Nat.pow_lt_pow_right hq_prime.one_lt (by omega : E - 1 < E)
    exact Nat.not_lt.mpr (Nat.le_of_dvd (pow_pos hq_prime.pos _) hpow_dvd') hlt_pow
  push Not at hnot_all_div_q
  obtain ⟨n₀, hn₀_not_div⟩ := hnot_all_div_q
  have hn₀_pos : 1 ≤ n₀ := by
    rcases Nat.eq_zero_or_pos n₀ with rfl | hpos
    · exfalso
      apply hn₀_not_div 0
      rw [CuspFormClass.qExpansion_coeff_zero _ one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map N)]
      simp
    · exact hpos
  obtain ⟨zu₀, hzu₀⟩ := hH_lat u₀ n₀
  obtain ⟨p₁, p₂, j, r, hq_lt_p₁, -, hp₁_prime, -, -, ⟨zr, rfl⟩, hcong⟩ :=
    exists_primes_hecke_congr_of_mem_diamondIntegralLattice
      (by omega : 1 ≤ k) u₀ hq_prime.pos hn₀_pos hH_lat
  obtain ⟨z₁, hz₁⟩ := hH_div_q (p₁ * (p₁ * n₀))
  obtain ⟨z₂, hz₂⟩ := hH_div_q (p₂ * (p₁ * n₀))
  rw [hz₁, hz₂, ← hzu₀] at hcong
  have hZ_eq :
      (q : ℤ) * (z₁ - z₂) + ((p₁ ^ j : ℕ) : ℤ) * zu₀ = (q : ℤ) * zr := by
    apply Int.cast_injective (α := ℂ)
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast] at hcong
    push_cast
    linear_combination hcong
  have hq_dvd_prod : (q : ℤ) ∣ ((p₁ ^ j : ℕ) : ℤ) * zu₀ :=
    ⟨zr - (z₁ - z₂), by linarith⟩
  have hcop_qp₁ : Nat.Coprime q (p₁ ^ j) := by
    refine (hq_prime.coprime_iff_not_dvd.mpr ?_).pow_right j
    intro hdvd
    exact hq_lt_p₁.ne ((Nat.prime_dvd_prime_iff_eq hq_prime hp₁_prime).mp hdvd)
  obtain ⟨z_quot, hz_quot⟩ :=
    (Nat.isCoprime_iff_coprime.mpr hcop_qp₁).dvd_of_dvd_mul_left hq_dvd_prod
  apply hn₀_not_div z_quot
  rw [← hzu₀, hz_quot]
  rfl

end Helpers

/-- **Rationality preservation under diamond operators on $S_k(\Gamma_1(N))$**: for every integer
weight $k \in \mathbb{Z}$, level $N \ge 1$, and unit $d \in (\mathbb{Z}/N\mathbb{Z})^\times$, if a
cusp form $H \in S_k(\Gamma_1(N))$ has rational $q$-expansion coefficients at $\infty$, then
$\langle d \rangle H \in S_k(\Gamma_1(N))$ also has rational $q$-expansion coefficients at
$\infty$. -/
theorem exists_rat_qExpansion_coeff_diamondOpCusp {N : ℕ} [NeZero N] {k : ℤ}
    (d : (ZMod N)ˣ) (H : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hH : ∀ n : ℕ, ∃ r : ℚ, (qExpansion 1 H).coeff n = r) :
    ∀ n : ℕ, ∃ r : ℚ, (qExpansion 1 (TauCeti.diamondOpCusp k d H)).coeff n = r := by
  let RQ : Subring ℂ := (algebraMap ℚ ℂ).range
  have hRQ {x : ℂ} : x ∈ RQ ↔ ∃ r : ℚ, x = r :=
    ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩⟩
  suffices hshift :
      ∀ (m : ℕ) (k₁ : ℤ), 2 ≤ k₁ + 12 * (m : ℤ) →
        ∀ F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k₁,
          (∀ n : ℕ, (qExpansion 1 F).coeff n ∈ RQ) →
          ∀ n : ℕ, (qExpansion 1 (TauCeti.diamondOpCusp k₁ d F)).coeff n ∈ RQ by
    intro n
    exact hRQ.mp (hshift (2 - k).toNat k (by omega) H (fun i ↦ hRQ.mpr (hH i)) n)
  intro m
  induction m with
  | zero =>
    intro k₁ hk₁ F hF n
    exact hRQ.mpr (exists_rat_qExpansion_coeff_diamondOpCusp_of_two_le
      (by omega : 2 ≤ k₁) d F (fun i ↦ hRQ.mp (hF i)) n)
  | succ m ih =>
    intro k₁ hk₁ F hF
    have hFΔ : ∀ n : ℕ,
        (qExpansion 1 (F.mulModularForm (gamma1DiscriminantMod N))).coeff n ∈ RQ := by
      rw [qExpansion_mulModularForm_gamma1DiscriminantMod]
      exact (forall_coeff_mul_discriminant_mem_iff RQ (qExpansion 1 F)).mpr hF
    have hk₁' : 2 ≤ (k₁ + 12) + 12 * (m : ℤ) := by
      push_cast at hk₁ ⊢
      omega
    have hdFΔ := ih (k₁ + 12) hk₁'
      (F.mulModularForm (gamma1DiscriminantMod N)) hFΔ
    have hmul : ∀ n : ℕ,
        (qExpansion 1 (TauCeti.diamondOpCusp k₁ d F) *
          qExpansion 1 ModularForm.discriminant).coeff n ∈ RQ := by
      intro n
      rw [← qExpansion_mulModularForm_gamma1DiscriminantMod,
        ← diamondOpCusp_mulModularForm_gamma1DiscriminantMod]
      exact hdFΔ n
    exact (forall_coeff_mul_discriminant_mem_iff RQ _).mp hmul

/-- **$\mathbb{Z}$-integrality preservation under diamond operators on $S_k(\Gamma_1(N))$**: for
every integer weight $k \in \mathbb{Z}$, level $N \ge 1$, and unit
$d \in (\mathbb{Z}/N\mathbb{Z})^\times$, if a cusp form $G \in S_k(\Gamma_1(N))$ has integer
$q$-expansion coefficients at $\infty$, then $\langle d \rangle G \in S_k(\Gamma_1(N))$ also has
integer $q$-expansion coefficients at $\infty$. -/
theorem exists_int_qExpansion_coeff_diamondOpCusp {N : ℕ} [NeZero N] {k : ℤ}
    (d : (ZMod N)ˣ) (G : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hG : ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 G).coeff n = z) :
    ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 (TauCeti.diamondOpCusp k d G)).coeff n = z := by
  let RZ : Subring ℂ := (Int.castRingHom ℂ).range
  have hRZ {x : ℂ} : x ∈ RZ ↔ ∃ z : ℤ, x = z :=
    ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩⟩
  suffices hshift :
      ∀ (m : ℕ) (k₁ : ℤ), 2 ≤ k₁ + 12 * (m : ℤ) →
        ∀ F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k₁,
          (∀ n : ℕ, (qExpansion 1 F).coeff n ∈ RZ) →
          ∀ n : ℕ, (qExpansion 1 (TauCeti.diamondOpCusp k₁ d F)).coeff n ∈ RZ by
    intro n
    exact hRZ.mp (hshift (2 - k).toNat k (by omega) G (fun i ↦ hRZ.mpr (hG i)) n)
  intro m
  induction m with
  | zero =>
    intro k₁ hk₁ F hF n
    exact hRZ.mpr (exists_int_qExpansion_coeff_diamondOpCusp_of_two_le
      (by omega : 2 ≤ k₁) d F (fun i ↦ hRZ.mp (hF i)) n)
  | succ m ih =>
    intro k₁ hk₁ F hF
    have hFΔ : ∀ n : ℕ,
        (qExpansion 1 (F.mulModularForm (gamma1DiscriminantMod N))).coeff n ∈ RZ := by
      rw [qExpansion_mulModularForm_gamma1DiscriminantMod]
      exact (forall_coeff_mul_discriminant_mem_iff RZ (qExpansion 1 F)).mpr hF
    have hk₁' : 2 ≤ (k₁ + 12) + 12 * (m : ℤ) := by
      push_cast at hk₁ ⊢
      omega
    have hdFΔ := ih (k₁ + 12) hk₁'
      (F.mulModularForm (gamma1DiscriminantMod N)) hFΔ
    have hmul : ∀ n : ℕ,
        (qExpansion 1 (TauCeti.diamondOpCusp k₁ d F) *
          qExpansion 1 ModularForm.discriminant).coeff n ∈ RZ := by
      intro n
      rw [← qExpansion_mulModularForm_gamma1DiscriminantMod,
        ← diamondOpCusp_mulModularForm_gamma1DiscriminantMod]
      exact hdFΔ n
    exact (forall_coeff_mul_discriminant_mem_iff RZ _).mp hmul

/-- **$\mathbb{Z}_{(\ell)}$-integrality preservation under diamond operators on
$S_k(\Gamma_1(N))$**: for every prime $\ell$, integer weight $k \in \mathbb{Z}$, level $N \ge 1$,
and unit $d \in (\mathbb{Z}/N\mathbb{Z})^\times$, if $G \in S_k(\Gamma_1(N))$ has all
$q$-expansion coefficients at $\infty$ in `ModularForm.ratIntAtPrimeSubring ℓ`, then so does
$\langle d \rangle G$. -/
theorem qExpansion_coeff_diamondOpCusp_mem_ratIntAtPrimeSubring {ℓ N : ℕ} (hℓ : ℓ.Prime)
    [NeZero N] {k : ℤ} (d : (ZMod N)ˣ)
    (G : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hG : ∀ n : ℕ, (qExpansion 1 G).coeff n ∈ ModularForm.ratIntAtPrimeSubring ℓ) :
    ∀ n : ℕ,
      (qExpansion 1 (TauCeti.diamondOpCusp k d G)).coeff n ∈
        ModularForm.ratIntAtPrimeSubring ℓ := by
  have hG_rat (n : ℕ) : ∃ r : ℚ, (qExpansion 1 G).coeff n = r := by
    obtain ⟨r, -, hr⟩ := ModularForm.mem_ratIntAtPrimeSubring_iff.mp (hG n)
    exact ⟨r, hr.symm⟩
  obtain ⟨D, hD_ne, hD_int⟩ := CuspForm.exists_nsmul_qExpansion_coeff_eq_intCast G hG_rat
  obtain ⟨a, M₀, hD_eq, hcop_M₀⟩ := exists_pow_mul_coprime hℓ D hD_ne
  have hM₀_ne : M₀ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hD_eq
    exact hD_ne hD_eq
  have hM₀_int (n : ℕ) :
      ∃ z : ℤ, (qExpansion 1 ((M₀ • G : CuspForm ((Gamma1 N).map (mapGL ℝ)) k))).coeff n = z := by
    obtain ⟨r, hcop_r, hr⟩ := ModularForm.mem_ratIntAtPrimeSubring_iff.mp (hG n)
    obtain ⟨zD, hzD⟩ := hD_int n
    have hDrQ : (D : ℚ) * r = (zD : ℚ) := by
      apply Rat.cast_injective (α := ℂ)
      rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast, hr, ← nsmul_eq_mul]
      exact hzD
    have hrdQ : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hcrossQ : ((D : ℤ) : ℚ) * (r.num : ℚ) = (zD : ℚ) * ((r.den : ℤ) : ℚ) := by
      have h1 : (D : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) = (zD : ℚ) := by
        rwa [Rat.num_div_den r]
      push_cast
      field_simp [hrdQ] at h1
      linarith
    have hcross : (D : ℤ) * r.num = zD * (r.den : ℤ) :=
      Int.cast_injective (α := ℚ) (by simpa using hcrossQ)
    have habs : D * r.num.natAbs = zD.natAbs * r.den := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hcross
    have hden_dvd_D : r.den ∣ D :=
      r.reduced.symm.dvd_of_dvd_mul_right ⟨zD.natAbs, by linarith⟩
    rw [hD_eq] at hden_dvd_D
    have hden_dvd_M₀ : r.den ∣ M₀ :=
      (hcop_r.pow_left a).symm.dvd_of_dvd_mul_left hden_dvd_D
    obtain ⟨t, ht⟩ := hden_dvd_M₀
    refine ⟨(t : ℤ) * r.num, ?_⟩
    rw [qExpansion_nsmul_cuspForm_coeff, ← hr, nsmul_eq_mul, ht]
    have hMrQ : (r.den * t : ℚ) * r = ((t : ℤ) * r.num : ℚ) := by
      rw [mul_comm (r.den : ℚ) (t : ℚ), mul_assoc, mul_comm (r.den : ℚ) r, Rat.mul_den_eq_num]
      push_cast
      rfl
    simpa using congrArg (Rat.cast : ℚ → ℂ) hMrQ
  have hdM₀_int := exists_int_qExpansion_coeff_diamondOpCusp d (M₀ • G) hM₀_int
  have hM₀_not_mod : ¬ ModularForm.IsRatIntModZeroAt ℓ (M₀ : ℂ) := by
    rw [ModularForm.isRatIntModZeroAt_natCast_iff]
    exact hℓ.coprime_iff_not_dvd.mp hcop_M₀
  have hM₀_inv_mem : (M₀ : ℂ)⁻¹ ∈ ModularForm.ratIntAtPrimeSubring ℓ :=
    ModularForm.inv_mem_ratIntAtPrimeSubring hℓ
      (ModularForm.natCast_mem_ratIntAtPrimeSubring ℓ M₀) hM₀_not_mod
  have hM₀C : (M₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM₀_ne
  intro n
  obtain ⟨z, hz⟩ := hdM₀_int n
  rw [map_nsmul, qExpansion_nsmul_cuspForm_coeff, nsmul_eq_mul] at hz
  have hprod_mem :
      (M₀ : ℂ)⁻¹ * ((M₀ : ℂ) * (qExpansion 1 (TauCeti.diamondOpCusp k d G)).coeff n) ∈
        ModularForm.ratIntAtPrimeSubring ℓ := by
    rw [hz]
    exact (ModularForm.ratIntAtPrimeSubring ℓ).mul_mem hM₀_inv_mem
      (ModularForm.intCast_mem_ratIntAtPrimeSubring ℓ z)
  rwa [inv_mul_cancel_left₀ hM₀C] at hprod_mem

end CuspForm

namespace ModularForm

/-- **Discriminant descent of subring $q$-expansion stability from $S_{12 + k}(\Gamma_1(N))$ to
$M_k(\Gamma_1(N))$**: for any subring $R \subseteq \mathbb{C}$, if $\langle d \rangle$ preserves
$R$-valued $q$-expansions on $S_{12 + k}(\Gamma_1(N))$, then $\langle d \rangle$ preserves
$R$-valued $q$-expansions on $M_k(\Gamma_1(N))$. -/
theorem qExpansion_coeff_diamondOp_mem_of_cuspForm {N : ℕ} [NeZero N] {k : ℤ}
    (R : Subring ℂ) (d : (ZMod N)ˣ)
    (hcusp : ∀ F : CuspForm ((Gamma1 N).map (mapGL ℝ)) (12 + k),
      (∀ n : ℕ, (qExpansion 1 F).coeff n ∈ R) →
      ∀ n : ℕ, (qExpansion 1 (TauCeti.diamondOpCusp (12 + k) d F)).coeff n ∈ R)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hf : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ R) :
    ∀ n : ℕ, (qExpansion 1 (TauCeti.diamondOp k d f)).coeff n ∈ R := by
  let F₀ : CuspForm ((Gamma1 N).map (mapGL ℝ)) (12 + k) :=
    (CuspForm.gamma1DiscriminantCusp N).mulModularForm f
  have hF₀ : ∀ n : ℕ, (qExpansion 1 F₀).coeff n ∈ R := by
    dsimp only [F₀]
    rw [CuspForm.qExpansion_gamma1DiscriminantCusp_mulModularForm]
    exact (CuspForm.forall_coeff_mul_discriminant_mem_iff R (qExpansion 1 f)).mpr hf
  have hdF₀ := hcusp F₀ hF₀
  have hmul : ∀ n : ℕ,
      (qExpansion 1 (TauCeti.diamondOp k d f) *
        qExpansion 1 ModularForm.discriminant).coeff n ∈ R := by
    intro n
    rw [← CuspForm.qExpansion_gamma1DiscriminantCusp_mulModularForm,
      ← CuspForm.diamondOpCusp_gamma1DiscriminantCusp_mulModularForm]
    exact hdF₀ n
  exact (CuspForm.forall_coeff_mul_discriminant_mem_iff R _).mp hmul

/-- **$\mathbb{Z}$-integrality preservation under diamond operators on $M_k(\Gamma_1(N))$**: for
every integer weight $k \in \mathbb{Z}$, level $N \ge 1$, and unit
$d \in (\mathbb{Z}/N\mathbb{Z})^\times$, if a modular form $f \in M_k(\Gamma_1(N))$ has integer
$q$-expansion coefficients at $\infty$, then $\langle d \rangle f \in M_k(\Gamma_1(N))$ also has
integer $q$-expansion coefficients at $\infty$. -/
theorem exists_int_qExpansion_coeff_diamondOp {N : ℕ} [NeZero N] {k : ℤ}
    (d : (ZMod N)ˣ) (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)
    (hf : ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 f).coeff n = z) :
    ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 (TauCeti.diamondOp k d f)).coeff n = z := by
  let RZ : Subring ℂ := (Int.castRingHom ℂ).range
  have hRZ {x : ℂ} : x ∈ RZ ↔ ∃ z : ℤ, x = z :=
    ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩⟩
  have hmem := qExpansion_coeff_diamondOp_mem_of_cuspForm RZ d
    (fun F hF n ↦ hRZ.mpr (CuspForm.exists_int_qExpansion_coeff_diamondOpCusp d F
      (fun i ↦ hRZ.mp (hF i)) n))
    f (fun i ↦ hRZ.mpr (hf i))
  exact fun n ↦ hRZ.mp (hmem n)

end ModularForm

end
