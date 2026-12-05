/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.HodgeStructure.MonodromyWeight
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixed Hodge Monodromy Filtration, Primitive Decomposition, Polarizations, and `sl₂`-Triples

Structural theory of Deligne's monodromy weight filtration `W(N, w)` centered at weight `w`:
Deligne's convolution formula and `N ^ 3 = 0` closed form; primitive submodules `P_{w + r}` and
Lefschetz decomposition `Gr_k^W = ⨁ j, N ^ j P_{k + 2j}`; polarization orthogonality
`W_k^⊥ = W_{2w - 1 - k}` and nondegenerate polarized forms `Q_r`; `sl₂`-triple weight splitting,
`tr(Y) = 0`, and `P_{w + r} ↔ ker(N⁺) ∩ V_{w + r}`; plus rank-`2` elliptic and rank-`3` Type III
ground realizations and sharpness checks.
-/
public section
namespace PaperLib.AlgebraicGeometry.HodgeStructure
open LinearMap
open scoped DirectSum
/-! ### 1. Deligne's Convolution Formula and Closed Forms -/
section ConvolutionFormula
universe u v
variable {R : Type u} {V : Type v} [Ring R] [AddCommGroup V] [Module R V]
private theorem pow_succ_l (N : V →ₗ[R] V) (r : ℕ) (x : V) :
    (N ^ (r + 1)) x = N ((N ^ r) x) := by rw [pow_succ', mul_apply_eq_comp]

private theorem pow_succ_r (N : V →ₗ[R] V) (r : ℕ) (x : V) :
    (N ^ (r + 1)) x = (N ^ r) (N x) := by rw [pow_succ, mul_apply_eq_comp]

private theorem pow_add_ap (N : V →ₗ[R] V) (a b : ℕ) (x : V) :
    (N ^ (a + b)) x = (N ^ a) ((N ^ b) x) := by rw [pow_add, mul_apply_eq_comp]

private theorem pow_zero_le {N : V →ₗ[R] V} {d r : ℕ} (hd : N ^ d = 0) (hdr : d ≤ r) :
    N ^ r = 0 := by rw [← Nat.add_sub_of_le hdr, pow_add, hd, zero_mul]

/-- Deligne's convolution submodule `⨆_{q - p ≤ k - w} (ker (N ^ (q + 1)) ⊓ range (N ^ p))`. -/
@[expose] def monodromyConvolutionSubmodule (N : V →ₗ[R] V) (w k : ℤ) : Submodule R V :=
  ⨆ (p : ℕ) (q : ℕ) (_ : (q : ℤ) - (p : ℤ) ≤ k - w),
    LinearMap.ker (N ^ (q + 1)) ⊓ LinearMap.range (N ^ p)

/-- Each kernel-image intersection with `q - p ≤ k - w` lies in `monodromyConvolutionSubmodule`. -/
theorem ker_inf_range_le_monodromyConvolution (N : V →ₗ[R] V) (w k : ℤ) {p q : ℕ}
    (h : (q : ℤ) - (p : ℤ) ≤ k - w) :
    LinearMap.ker (N ^ (q + 1)) ⊓ LinearMap.range (N ^ p) ≤
      monodromyConvolutionSubmodule N w k :=
  le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le h le_rfl))

/-- `monodromyConvolutionSubmodule N w` is increasing in `k`. -/
theorem monodromyConvolutionSubmodule_monotone (N : V →ₗ[R] V) (w : ℤ) :
    Monotone (monodromyConvolutionSubmodule N w) := fun _ _ hjk ↦
  iSup₂_mono fun _ _ ↦ iSup_le fun h ↦ le_iSup_of_le (h.trans (by omega)) le_rfl

/-- `N` maps `monodromyConvolutionSubmodule N w k` into step `k - 2`. -/
theorem monodromyConvolutionSubmodule_map_le (N : V →ₗ[R] V) (w k : ℤ) :
    (monodromyConvolutionSubmodule N w k).map N ≤ monodromyConvolutionSubmodule N w (k - 2) := by
  refine Submodule.map_le_iff_le_comap.mpr (iSup₂_le fun p q ↦ iSup_le fun hpq x ⟨hxk, hxr⟩ ↦ ?_)
  cases q with
  | zero =>
    have h0 : N x = 0 := by have : (N ^ 1) x = 0 := hxk; rwa [pow_one] at this
    change N x ∈ monodromyConvolutionSubmodule N w (k - 2); rw [h0]; exact Submodule.zero_mem _
  | succ q =>
    refine ker_inf_range_le_monodromyConvolution N w (k - 2) (p := p + 1) (q := q)
      (by push_cast at hpq ⊢; omega) ⟨?_, ?_⟩
    · change (N ^ (q + 1)) (N x) = 0; rw [← pow_succ_r]; exact hxk
    · obtain ⟨z, rfl⟩ := hxr; exact ⟨z, pow_succ_l N p z⟩

private theorem mem_monodromyWeight_of_ker_range {N : V →ₗ[R] V} {W : ℤ → Submodule R V}
    (hW : IsMonodromyWeightFiltration N 0 W) {p q : ℕ} {x : V}
    (hxker : (N ^ (q + 1)) x = 0) (hxran : x ∈ LinearMap.range (N ^ p)) :
    x ∈ W ((q : ℤ) - (p : ℤ)) := by
  obtain ⟨z, rfl⟩ := hxran; obtain ⟨b₀, hb₀⟩ := hW.exists_top
  have hdec : ∀ (n : ℕ) (b : ℤ), z ∈ W b → b - (q + p : ℤ) ≤ n → z ∈ W (q + p : ℤ) := by
    intro n; induction n with
    | zero => intro b hzb hbn; exact hW.monotone (by omega) hzb
    | succ n ih =>
      intro b hzb hbn; by_cases hle : b ≤ (q + p : ℤ)
      · exact hW.monotone hle hzb
      · have hbz : (N ^ b.toNat) z = 0 := by
          have hqp : (N ^ (q + 1 + p)) z = 0 := by rwa [pow_add_ap]
          rw [← Nat.add_sub_of_le (by omega : q + 1 + p ≤ b.toNat), add_comm (q + 1 + p),
            pow_add_ap, hqp, map_zero]
        have hstep := ((injective_monodromyGradedMap_iff hW.map_mem 0 b.toNat).mp
          (hW.bijective_graded b.toNat).1) z (by rwa [zero_add, Int.toNat_of_nonneg (by omega)])
          (by rw [hbz]; exact Submodule.zero_mem _)
        exact ih (b - 1) (by rwa [zero_add, Int.toNat_of_nonneg (by omega)] at hstep) (by omega)
  have hpow := pow_apply_mem_filtration hW.map_mem p (q + p : ℤ)
    (hdec (b₀ - (q + p : ℤ)).toNat b₀ (hb₀.symm ▸ Submodule.mem_top) (by omega))
  rwa [show (q : ℤ) + (p : ℤ) - 2 * (p : ℤ) = (q : ℤ) - (p : ℤ) by ring] at hpow

private theorem monodromyWeight_le_convolution_zero :
    ∀ (d : ℕ) {V : Type v} [AddCommGroup V] [Module R V] {N : V →ₗ[R] V} (hd : N ^ d = 0)
      (m : ℤ), monodromyWeightFiltration N ⟨d, hd⟩ 0 m ≤ monodromyConvolutionSubmodule N 0 m
  | 0, V, _, _, N, hd, _ => fun x _ ↦ by
    have h1 : (1 : Module.End R V) = 0 := by simpa using hd
    rw [show x = 0 by simpa using DFunLike.congr_fun h1 x]; exact Submodule.zero_mem _
  | 1, V, _, _, N, hd, m => by
    have hN0 : N = 0 := by simpa using hd
    subst hN0; rw [monodromyWeightFiltration_zero]; split_ifs with hm
    · exact fun x _ ↦ ker_inf_range_le_monodromyConvolution 0 0 m (p := 0) (q := 0) (by omega)
        ⟨by simp, ⟨x, by simp⟩⟩
    · exact bot_le
  | d + 2, V, _, _, N, hd, m => by
    have hN : IsNilpotent N := ⟨d + 2, hd⟩
    by_cases hm_lo : m ≤ -((d + 2 : ℕ) : ℤ)
    · rw [monodromyWeightFiltration_eq_bot_of_pow_eq_zero hN hd 0 (by omega)]; exact bot_le
    by_cases hm_hi : ((d + 2 : ℕ) : ℤ) - 1 ≤ m
    · exact fun x _ ↦ ker_inf_range_le_monodromyConvolution N 0 m (p := 0) (q := d + 1)
        (by push_cast at hm_hi ⊢; omega)
        ⟨by change (N ^ (d + 2)) x = 0; rw [hd]; rfl, ⟨x, by simp⟩⟩
    have hW := isMonodromyWeightFiltration_monodromyWeightFiltration N hN 0
    have hW_bot : monodromyWeightFiltration N hN 0 (-((d + 1 : ℕ) : ℤ)) =
        LinearMap.range (N ^ (d + 1)) := by
      have h := monodromyWeightFiltration_add_one_sub_eq_range hN (by omega : 1 ≤ d + 2) hd 0
      rwa [show (0 : ℤ) + 1 - ((d + 2 : ℕ) : ℤ) = -((d + 1 : ℕ) : ℤ) by push_cast; ring,
        show d + 2 - 1 = d + 1 by omega] at h
    have hI_le : ∀ m' : ℤ, -((d + 1 : ℕ) : ℤ) ≤ m' →
        LinearMap.range (N ^ (d + 1)) ≤ monodromyConvolutionSubmodule N 0 m' := by
      rintro m' hm' _ ⟨z, rfl⟩
      exact ker_inf_range_le_monodromyConvolution N 0 m' (p := d + 1) (q := 0)
        (by push_cast at hm' ⊢; omega)
        ⟨by change (N ^ 1) ((N ^ (d + 1)) z) = 0; rw [pow_one, ← pow_succ_l, hd]; rfl, ⟨z, rfl⟩⟩
    by_cases hm_bot : m = -((d + 1 : ℕ) : ℤ)
    · subst m; rw [hW_bot]; exact hI_le _ le_rfl
    have hm_gt : -((d + 1 : ℕ) : ℤ) < m := by push_cast at hm_lo ⊢; omega
    have hm_lt : m < ((d + 1 : ℕ) : ℤ) := by push_cast at hm_hi ⊢; omega
    let K := LinearMap.ker (N ^ (d + 1)); let I := (LinearMap.range (N ^ (d + 1))).submoduleOf K
    have hNK : ∀ x : V, N x ∈ K := fun x ↦ by
      change (N ^ (d + 1)) (N x) = 0; rw [← pow_succ_r, hd]; rfl
    have hNpowK : ∀ (r : ℕ) (x : K), (N ^ r) x.1 ∈ K
      | 0, x => x.2 | r + 1, x => by rw [pow_succ_l]; exact hNK _
    let Nbar : (K ⧸ I) →ₗ[R] (K ⧸ I) := Submodule.mapQ I I (N.restrict fun x _ ↦ hNK x)
      fun x ⟨z, hz⟩ ↦ by
        have hz' : (N ^ (d + 1)) z = x.1 := hz; change N x.1 ∈ LinearMap.range (N ^ (d + 1))
        rw [show N x.1 = 0 by rw [← hz', ← pow_succ_l, hd]; rfl]; exact Submodule.zero_mem _
    have hNbar_pow : ∀ (r : ℕ) (x : K),
        (Nbar ^ r) (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨(N ^ r) x.1, hNpowK r x⟩ :=
      fun r ↦ by induction r with
        | zero => intro _; rfl
        | succ r ih => intro x; rw [pow_succ_l, ih x]
                       exact congrArg _ (Subtype.ext (pow_succ_l N r x.1).symm)
    have hNbar_d : Nbar ^ (d + 1) = 0 := LinearMap.ext fun q ↦ Submodule.Quotient.induction_on I q
      fun x ↦ by
        rw [hNbar_pow (d + 1) x, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨x.1, rfl⟩
    have hW_top : monodromyWeightFiltration N hN 0 (d : ℤ) = K := by
      simpa [show (0 : ℤ) + ((d + 2 : ℕ) : ℤ) - 2 = (d : ℤ) by push_cast; ring] using
        monodromyWeightFiltration_add_sub_two_eq_ker hN (by omega : 1 ≤ d + 2) hd 0
    let Wbar : ℤ → Submodule R (K ⧸ I) := fun k ↦
      ((monodromyWeightFiltration N hN 0 k).submoduleOf K).map I.mkQ
    have hmem_Wbar : ∀ (j : ℤ) (x : K), -((d + 1 : ℕ) : ℤ) ≤ j →
        (Submodule.Quotient.mk x ∈ Wbar j ↔ x.1 ∈ monodromyWeightFiltration N hN 0 j) :=
      fun j x hj ↦ ⟨fun ⟨y, hy, hyx⟩ ↦ by
        rw [show x.1 = y.1 - (y.1 - x.1) by abel]
        exact Submodule.sub_mem _ hy
          (hW.monotone hj (hW_bot.symm ▸ (Submodule.Quotient.eq I).mp hyx)), fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hWbar_bot : ∀ j : ℤ, j ≤ -((d + 1 : ℕ) : ℤ) → Wbar j = ⊥ := fun j hj ↦
      eq_bot_iff.mpr <| by
        rintro _ ⟨x, hx, rfl⟩
        exact (Submodule.mem_bot R).mpr <| (Submodule.Quotient.mk_eq_zero I).mpr
          (by change x.1 ∈ LinearMap.range (N ^ (d + 1)); rw [← hW_bot]; exact hW.monotone hj hx)
    have hWbar_top : ∀ j : ℤ, (d : ℤ) ≤ j → Wbar j = ⊤ := fun j hj ↦
      eq_top_iff.mpr fun q _ ↦ Submodule.Quotient.induction_on I q fun x ↦
        ⟨x, hW.monotone hj (hW_top.symm ▸ x.2), rfl⟩
    have hWbar_is : IsMonodromyWeightFiltration Nbar 0 Wbar := by
      refine ⟨fun _ _ hjk ↦ Submodule.map_mono (Submodule.comap_mono (hW.monotone hjk)),
        ⟨d, hWbar_top d le_rfl⟩, ⟨-((d + 1 : ℕ) : ℤ), hWbar_bot _ le_rfl⟩,
        by rintro k _ ⟨x, hx, rfl⟩; exact ⟨⟨N x.1, hNK x.1⟩, hW.map_mem k x.1 hx, rfl⟩,
        fun r ↦ ?_⟩
      rw [bijective_monodromyGradedMap_iff]
      have hbij := (bijective_monodromyGradedMap_iff hW.map_mem 0 r).mp (hW.bijective_graded r)
      refine ⟨fun q ⟨x, hx, hx_eq⟩ hNq ↦ ?_, fun q ⟨y, hy, hy_eq⟩ ↦ ?_⟩
      · subst hx_eq; by_cases hr : d + 1 ≤ r
        · rw [hWbar_top _ (by omega)]; exact Submodule.mem_top
        · change (Nbar ^ r) (Submodule.Quotient.mk x) ∈ _ at hNq; rw [hNbar_pow r x] at hNq
          exact ⟨x, hbij.1 x.1 hx ((hmem_Wbar _ _ (by push_cast; omega)).mp hNq), rfl⟩
      · subst hy_eq; by_cases hr : d + 1 ≤ r
        · refine ⟨0, Submodule.zero_mem _, ?_⟩
          have hbot : (Submodule.Quotient.mk y : K ⧸ I) = 0 :=
            (Submodule.mem_bot R).mp (hWbar_bot (0 - (r : ℤ)) (by push_cast; omega) ▸ ⟨y, hy, rfl⟩)
          change (Nbar ^ r) 0 - Submodule.Quotient.mk y ∈ _
          rw [map_zero, hbot, sub_self]; exact Submodule.zero_mem _
        · obtain ⟨x, hx, hxy⟩ := hbij.2 y.1 hy
          have hxK : x ∈ K := hW_top ▸ hW.monotone (by omega) hx
          exact ⟨Submodule.Quotient.mk ⟨x, hxK⟩, ⟨⟨x, hxK⟩, hx, rfl⟩, by
            rw [hNbar_pow r ⟨x, hxK⟩]
            exact ⟨⟨(N ^ r) x - y.1, Submodule.sub_mem K (hNpowK r ⟨x, hxK⟩) y.2⟩, hxy, rfl⟩⟩
    intro x hx; have hxK : x ∈ K := hW_top ▸ hW.monotone (by push_cast at hm_lt ⊢; omega) hx
    have hπx : Submodule.Quotient.mk ⟨x, hxK⟩ ∈ monodromyConvolutionSubmodule Nbar 0 m :=
      monodromyWeight_le_convolution_zero (d + 1) hNbar_d m
        ((hWbar_is.eq_monodromyWeightFiltration ⟨d + 1, hNbar_d⟩) ▸ ⟨⟨x, hxK⟩, hx, rfl⟩)
    have hle_target : monodromyConvolutionSubmodule Nbar 0 m ≤
        ((monodromyConvolutionSubmodule N 0 m).submoduleOf K).map I.mkQ := by
      refine iSup₂_le fun p q ↦ iSup_le fun hpq q0 ⟨hqker, ⟨z0, hz0⟩⟩ ↦ ?_
      refine Submodule.Quotient.induction_on I z0 (fun z hz0 ↦ ?_) hz0
      rw [hNbar_pow p z] at hz0; subst hz0
      have hker' : (N ^ (q + 1 + p)) z.1 ∈ LinearMap.range (N ^ (d + 1)) := by
        have h1 : (Nbar ^ (q + 1 + p)) (Submodule.Quotient.mk z) = 0 := by
          rw [pow_add_ap, hNbar_pow p z]; exact hqker
        rwa [hNbar_pow (q + 1 + p) z, Submodule.Quotient.mk_eq_zero] at h1
      refine ⟨⟨(N ^ p) z.1, hNpowK p z⟩, ?_, rfl⟩
      change (N ^ p) z.1 ∈ monodromyConvolutionSubmodule N 0 m; by_cases hsum : d + 1 ≤ q + p + 1
      · exact ker_inf_range_le_monodromyConvolution N 0 m hpq ⟨by
          change (N ^ (q + 1)) ((N ^ p) z.1) = 0
          rw [← pow_add_ap, ← Nat.add_sub_of_le (by omega : d + 1 ≤ q + 1 + p),
            add_comm (d + 1), pow_add_ap, LinearMap.mem_ker.mp z.2, map_zero], ⟨z.1, rfl⟩⟩
      · obtain ⟨u, hu⟩ := hker'; let r_exp : ℕ := d + 1 - (q + 1); let w_vec : V := (N ^ r_exp) u
        rw [show (N ^ p) z.1 = ((N ^ p) z.1 - w_vec) + w_vec by abel]
        exact Submodule.add_mem _ (ker_inf_range_le_monodromyConvolution N 0 m hpq ⟨by
          change (N ^ (q + 1)) ((N ^ p) z.1 - w_vec) = 0
          rw [map_sub, ← pow_add_ap, ← hu, show (N ^ (q + 1)) w_vec = (N ^ (d + 1)) u by
            dsimp only [w_vec]; rw [← pow_add_ap, show q + 1 + r_exp = d + 1 by omega], sub_self],
          ⟨z.1 - (N ^ (r_exp - p)) u, by
            rw [map_sub, ← pow_add_ap, Nat.add_sub_of_le (by omega : p ≤ r_exp)]⟩⟩)
          (ker_inf_range_le_monodromyConvolution N 0 m (p := r_exp) (q := q + 1)
            (by dsimp only [r_exp]; push_cast at hpq ⊢; omega)
            ⟨by change (N ^ (q + 2)) w_vec = 0; dsimp only [w_vec]
                rw [← pow_add_ap, show q + 2 + r_exp = d + 2 by omega, hd]; rfl, ⟨u, rfl⟩⟩)
    obtain ⟨y, hy, hyx⟩ := hle_target hπx; rw [show x = y.1 - (y.1 - x) by abel]
    exact Submodule.sub_mem _ hy (hI_le m (le_of_lt hm_gt) ((Submodule.Quotient.eq I).mp hyx))

/-- **Deligne's Convolution Theorem**: `W(N, w)_k = ⨆_{q - p ≤ k - w} (ker(N^{q+1}) ⊓ im(N^p))`. -/
theorem monodromyConvolutionSubmodule_eq (N : V →ₗ[R] V) (hN : IsNilpotent N) (w k : ℤ) :
    monodromyConvolutionSubmodule N w k = monodromyWeightFiltration N hN w k := by
  have hshift : monodromyConvolutionSubmodule N w k = monodromyConvolutionSubmodule N 0 (k - w) :=
    by simp only [monodromyConvolutionSubmodule, sub_zero]
  rw [hshift, monodromyWeightFiltration_apply_eq_zero_sub]; rcases hN with ⟨d, hd⟩
  refine le_antisymm ?_ (monodromyWeight_le_convolution_zero d hd (k - w))
  have hW := isMonodromyWeightFiltration_monodromyWeightFiltration N ⟨d, hd⟩ 0
  exact iSup₂_le fun p q ↦ iSup_le fun hpq x ⟨hxk, hxr⟩ ↦
    hW.monotone (by omega) (mem_monodromyWeight_of_ker_range hW (LinearMap.mem_ker.mp hxk) hxr)

/-- `monodromyConvolutionSubmodule N w` satisfies `IsMonodromyWeightFiltration N w`. -/
theorem isMonodromyWeightFiltration_monodromyConvolution (N : V →ₗ[R] V) (hN : IsNilpotent N)
    (w : ℤ) : IsMonodromyWeightFiltration N w (monodromyConvolutionSubmodule N w) := by
  rw [show monodromyConvolutionSubmodule N w = monodromyWeightFiltration N hN w from
    funext fun k ↦ monodromyConvolutionSubmodule_eq N hN w k]
  exact isMonodromyWeightFiltration_monodromyWeightFiltration N hN w

/-- **Uniqueness via Deligne's Convolution Formula**: any monodromy weight filtration of `N`
centered at `w` coincides with `monodromyConvolutionSubmodule N w`. -/
theorem monodromyConvolutionSubmodule_unique {N : V →ₗ[R] V} {w : ℤ} {W : ℤ → Submodule R V}
    (hW : IsMonodromyWeightFiltration N w W) : W = monodromyConvolutionSubmodule N w := by
  have hN := hW.isNilpotent
  exact (hW.eq_monodromyWeightFiltration hN).trans
    (funext fun k ↦ (monodromyConvolutionSubmodule_eq N hN w k).symm)

/-- **Six-case closed form of the monodromy weight filtration when `N ^ 3 = 0`**. -/
theorem monodromyWeightFiltration_of_cube_eq_zero {N : V →ₗ[R] V} (hN : IsNilpotent N)
    (hN3 : N ^ 3 = 0) (w k : ℤ) :
    monodromyWeightFiltration N hN w k =
      if k ≤ w - 3 then ⊥ else if k = w - 2 then LinearMap.range (N ^ 2)
      else if k = w - 1 then LinearMap.ker N ⊓ LinearMap.range N
      else if k = w then LinearMap.ker N ⊔ LinearMap.range N
      else if k = w + 1 then LinearMap.ker (N ^ 2) else ⊤ := by
  by_cases h1 : k ≤ w - 3
  · simp only [h1, ↓reduceIte]; exact monodromyWeightFiltration_eq_bot_of_pow_eq_zero hN hN3 w h1
  by_cases h2 : k = w - 2
  · subst k; simp only [show ¬ w - 2 ≤ w - 3 by omega, ↓reduceIte]
    convert monodromyWeightFiltration_add_one_sub_eq_range hN (by omega : 1 ≤ 3) hN3 w using 2
    omega
  by_cases h3 : k = w - 1
  · subst k; simp only [show ¬ w - 1 ≤ w - 3 by omega, show ¬ w - 1 = w - 2 by omega, ↓reduceIte]
    rw [← monodromyConvolutionSubmodule_eq]
    refine le_antisymm (iSup₂_le fun p q ↦ iSup_le fun hpq x ⟨hxk, hxr⟩ ↦ ?_)
      (fun x ⟨hxk, hxr⟩ ↦ ker_inf_range_le_monodromyConvolution N w (w - 1) (p := 1) (q := 0)
        (by omega) ⟨by change (N ^ 1) x = 0; rw [pow_one]; exact hxk, by simpa using hxr⟩)
    obtain ⟨z, rfl⟩ := hxr
    refine ⟨?_, ⟨(N ^ (p - 1)) z, by rw [← pow_succ_l, Nat.sub_add_cancel (by omega : 1 ≤ p)]⟩⟩
    cases q with
    | zero => change N ((N ^ p) z) = 0; rwa [← pow_one N]
    | succ q =>
      change N ((N ^ p) z) = 0; rw [← pow_succ_l, pow_zero_le hN3 (by omega : 3 ≤ p + 1)]; rfl
  by_cases h4 : k = w
  · subst k; simp only [show ¬ w ≤ w - 3 by omega, show ¬ w = w - 2 by omega,
      show ¬ w = w - 1 by omega, ↓reduceIte]; rw [← monodromyConvolutionSubmodule_eq]
    refine le_antisymm (iSup₂_le fun p q ↦ iSup_le fun hpq x ⟨hxk, hxr⟩ ↦ ?_)
      (sup_le (fun x hx ↦ ker_inf_range_le_monodromyConvolution N w w (p := 0) (q := 0) (by omega)
          ⟨by change (N ^ 1) x = 0; rw [pow_one]; exact hx, ⟨x, by simp⟩⟩)
        (by rintro _ ⟨z, rfl⟩; exact ker_inf_range_le_monodromyConvolution N w w (p := 1) (q := 1)
              (by omega) ⟨by change (N ^ 2) (N z) = 0; rw [← pow_succ_r, hN3]; rfl, ⟨z, by simp⟩⟩))
    obtain ⟨z, rfl⟩ := hxr; cases p with
    | zero =>
      have : q = 0 := by omega
      subst this; exact Submodule.mem_sup_left (by change N ((N ^ 0) z) = 0; rwa [← pow_one N])
    | succ p => exact Submodule.mem_sup_right ⟨(N ^ p) z, (pow_succ_l N p z).symm⟩
  by_cases h5 : k = w + 1
  · subst k; simp only [show ¬ w + 1 ≤ w - 3 by omega, show ¬ w + 1 = w - 2 by omega,
      show ¬ w + 1 = w - 1 by omega, show ¬ w + 1 = w by omega, ↓reduceIte]
    convert monodromyWeightFiltration_add_sub_two_eq_ker hN (by omega : 1 ≤ 3) hN3 w using 2
    omega
  · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
    exact monodromyWeightFiltration_eq_top_of_pow_eq_zero hN hN3 w (by omega)
end ConvolutionFormula
/-! ### 2. Primitive Submodules and Lefschetz Primitive Decomposition -/
section PrimitiveDecomposition
universe u v
variable {R : Type u} {V : Type v} [Ring R] [AddCommGroup V] [Module R V]
/-- Index-cast linear equivalence on associated graded modules `Gr_a^W ≃ₗ[R] Gr_b^W`. -/
@[expose] def filtrationGradedCast (W : ℤ → Submodule R V) {a b : ℤ} (h : a = b) :
    filtrationGraded W a ≃ₗ[R] filtrationGraded W b := h ▸ LinearEquiv.refl R (filtrationGraded W a)

private theorem filtrationGradedCast_mk (W : ℤ → Submodule R V) {a b : ℤ} (h : a = b) (x : W a) :
    filtrationGradedCast W h (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x.1, h ▸ x.2⟩ := by subst h; rfl

/-- Applying `N ^ j` drops weight by `2j` inside `monodromyWeightFiltration`. -/
theorem monodromyWeightFiltration_pow_mem (N : V →ₗ[R] V) (hN : IsNilpotent N) (w k : ℤ) (j : ℕ)
    {x : V} (hx : x ∈ monodromyWeightFiltration N hN w (k + 2 * (j : ℤ))) :
    (N ^ j) x ∈ monodromyWeightFiltration N hN w k := by
  have h := pow_apply_mem_filtration
    (fun m _ hm ↦ monodromyWeightFiltration_map_mem N hN w m hm) j (k + 2 * (j : ℤ)) hx
  rwa [add_sub_cancel_right] at h

/-- The `r`-th monodromy-primitive submodule
`P_{w + r} = ker (N ^ (r + 1) : Gr_{w + r}^W → Gr_{w - r - 2}^W)`. -/
@[expose] noncomputable def monodromyPrimitiveSubmodule (N : V →ₗ[R] V) (hN : IsNilpotent N) (w : ℤ)
    (r : ℕ) : Submodule R (filtrationGraded (monodromyWeightFiltration N hN w) (w + (r : ℤ))) :=
  LinearMap.ker (monodromyPrimitiveMap (monodromyWeightFiltration N hN w) N
    (fun k _ hx ↦ monodromyWeightFiltration_map_mem N hN w k hx) w r)

/-- Cast-free descending graded map `N ^ j : Gr_{k + 2j}^W →ₗ[R] Gr_k^W`. -/
@[expose] noncomputable def monodromyGradedDescendMap (N : V →ₗ[R] V) (hN : IsNilpotent N) (w k : ℤ)
    (j : ℕ) :
    filtrationGraded (monodromyWeightFiltration N hN w) (k + 2 * (j : ℤ)) →ₗ[R]
      filtrationGraded (monodromyWeightFiltration N hN w) k :=
  Submodule.mapQ _ _ ((N ^ j).restrict fun _ hx ↦ monodromyWeightFiltration_pow_mem N hN w k j hx)
    fun x hx ↦ monodromyWeightFiltration_pow_mem N hN w (k - 1) j
      (by rwa [show k - 1 + 2 * (j : ℤ) = k + 2 * (j : ℤ) - 1 by ring])

/-- Action of `monodromyGradedDescendMap` on quotient classes. -/
@[simp]
theorem monodromyGradedDescendMap_mk (N : V →ₗ[R] V) (hN : IsNilpotent N) (w k : ℤ) (j : ℕ)
    (x : monodromyWeightFiltration N hN w (k + 2 * (j : ℤ))) :
    monodromyGradedDescendMap N hN w k j (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(N ^ j) x.1, monodromyWeightFiltration_pow_mem N hN w k j x.2⟩ := by
  rfl

/-- The `j`-th Lefschetz summand `N ^ j P_{k + 2j}` inside `Gr_k^W` (`⊥` if `k + 2j < w`). -/
@[expose] noncomputable def monodromyLefschetzSummand (N : V →ₗ[R] V) (hN : IsNilpotent N) (w k : ℤ)
    (j : ℕ) : Submodule R (filtrationGraded (monodromyWeightFiltration N hN w) k) :=
  if h : w ≤ k + 2 * (j : ℤ) then
    let r : ℕ := (k + 2 * (j : ℤ) - w).toNat
    (monodromyPrimitiveSubmodule N hN w r).map (monodromyGradedDescendMap N hN w k j ∘ₗ
      (filtrationGradedCast (monodromyWeightFiltration N hN w)
        (by dsimp only [r]; omega)).toLinearMap)
  else ⊥

/-- Single-step descending shift `N : Gr_{w + r + 2}^W →ₗ[R] Gr_{w + r}^W` is injective. -/
theorem injective_monodromyGradedDescendMap_one (N : V →ₗ[R] V) (hN : IsNilpotent N) (w : ℤ)
    (r : ℕ) : Function.Injective (monodromyGradedDescendMap N hN w (w + (r : ℤ)) 1) := by
  have hW := isMonodromyWeightFiltration_monodromyWeightFiltration N hN w
  intro q₁ q₂ hq; refine Submodule.Quotient.induction_on _ q₁ (fun x₁ ↦
    Submodule.Quotient.induction_on _ q₂ (fun x₂ hq ↦ ?_)) hq
  rw [monodromyGradedDescendMap_mk, monodromyGradedDescendMap_mk, Submodule.Quotient.eq] at hq
  rw [Submodule.Quotient.eq]
  have hdiff : N (x₁.1 - x₂.1) ∈ monodromyWeightFiltration N hN w (w + (r : ℤ) - 1) := by
    have hq' : (N ^ 1) x₁.1 - (N ^ 1) x₂.1 ∈ monodromyWeightFiltration N hN w (w + (r : ℤ) - 1) :=
      hq
    rwa [pow_one, ← map_sub] at hq'
  have hfin := ((injective_monodromyGradedMap_iff hW.map_mem w (r + 2)).mp
    (hW.bijective_graded (r + 2)).1) (x₁.1 - x₂.1)
    (by convert Submodule.sub_mem _ x₁.2 x₂.2 using 2; push_cast; ring)
    (by rw [pow_succ_r]; convert pow_apply_mem_filtration hW.map_mem (r + 1) _ hdiff using 2
        push_cast; ring)
  change x₁.1 - x₂.1 ∈ monodromyWeightFiltration N hN w (w + (r : ℤ) + 2 * ((1 : ℕ) : ℤ) - 1)
  convert hfin using 2; push_cast; ring

/-- **Two-term Lefschetz step splitting**: `Gr_{w + r}^W = P_{w + r} ⊕ im(N)`. -/
theorem isCompl_monodromyPrimitive_range_step (N : V →ₗ[R] V) (hN : IsNilpotent N) (w : ℤ)
    (r : ℕ) :
    IsCompl (monodromyPrimitiveSubmodule N hN w r)
      (LinearMap.range (monodromyGradedDescendMap N hN w (w + (r : ℤ)) 1)) := by
  have hW := isMonodromyWeightFiltration_monodromyWeightFiltration N hN w
  have hbij := (bijective_monodromyGradedMap_iff hW.map_mem w (r + 2)).mp
    (hW.bijective_graded (r + 2))
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨fun q ⟨hqP, ⟨q', hq'⟩⟩ ↦ ?_, fun q _ ↦ ?_⟩
  · subst hq'; refine Submodule.Quotient.induction_on _ q' (fun y hqP ↦ ?_) hqP
    have hqP' : (N ^ (r + 2)) y.1 ∈ monodromyWeightFiltration N hN w (w - (r : ℤ) - 2 - 1) := by
      have h1 : monodromyPrimitiveMap _ N _ w r
          (monodromyGradedDescendMap N hN w (w + (r : ℤ)) 1 (Submodule.Quotient.mk y)) = 0 := hqP
      rw [monodromyGradedDescendMap_mk, monodromyPrimitiveMap_mk, Submodule.Quotient.mk_eq_zero]
        at h1
      have h2 : (N ^ (r + 1)) ((N ^ 1) y.1) ∈
          monodromyWeightFiltration N hN w (w - (r : ℤ) - 2 - 1) := h1
      rwa [pow_one, ← pow_succ_r] at h2
    have hy_prev := hbij.1 y.1 (by convert y.2 using 2; push_cast; ring)
      (by convert hqP' using 2; push_cast; ring)
    rw [monodromyGradedDescendMap_mk, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    change (N ^ 1) y.1 ∈ monodromyWeightFiltration N hN w (w + (r : ℤ) - 1)
    rw [pow_one]; convert hW.map_mem _ _ hy_prev using 2; push_cast; ring
  · refine Submodule.Quotient.induction_on _ q fun x ↦ ?_
    obtain ⟨y, hy, hxy⟩ := hbij.2 ((N ^ (r + 1)) x.1)
      (by convert pow_apply_mem_filtration hW.map_mem (r + 1) (w + (r : ℤ)) x.2 using 2
          push_cast; ring)
    have hy' : y ∈ monodromyWeightFiltration N hN w (w + (r : ℤ) + 2 * ((1 : ℕ) : ℤ)) := by
      convert hy using 2; push_cast; ring
    let q_img := monodromyGradedDescendMap N hN w (w + (r : ℤ)) 1 (Submodule.Quotient.mk ⟨y, hy'⟩)
    have hprim : Submodule.Quotient.mk x - q_img ∈ monodromyPrimitiveSubmodule N hN w r := by
      have hsub : Submodule.Quotient.mk x - q_img = Submodule.Quotient.mk (x - ⟨(N ^ 1) y, by
          rw [pow_one]; convert hW.map_mem _ _ hy using 2; push_cast; ring⟩) := rfl
      rw [monodromyPrimitiveSubmodule, LinearMap.mem_ker, hsub, monodromyPrimitiveMap_mk,
        Submodule.Quotient.mk_eq_zero]
      change (N ^ (r + 1)) (x.1 - (N ^ 1) y) ∈
        monodromyWeightFiltration N hN w (w - (r : ℤ) - 2 - 1)
      rw [pow_one, map_sub, ← pow_succ_r,
        show (N ^ (r + 1)) x.1 - (N ^ (r + 2)) y = -((N ^ (r + 2)) y - (N ^ (r + 1)) x.1) by abel]
      exact Submodule.neg_mem _ (by convert hxy using 2; push_cast; ring)
    rw [show Submodule.Quotient.mk x = (Submodule.Quotient.mk x - q_img) + q_img by abel]
    exact Submodule.add_mem_sup hprim ⟨Submodule.Quotient.mk ⟨y, hy'⟩, rfl⟩

/-- On primitive classes `P_{w + r}`, every descending iterate `N ^ j` with `j ≤ r` is injective. -/
theorem injective_monodromyGradedDescendMap_primitive (N : V →ₗ[R] V) (hN : IsNilpotent N)
    (w : ℤ) {r j : ℕ} (hjr : j ≤ r) :
    Function.Injective (LinearMap.domRestrict (monodromyGradedDescendMap N hN w
      (w + (r : ℤ) - 2 * (j : ℤ)) j ∘ₗ (filtrationGradedCast (monodromyWeightFiltration N hN w)
        (show w + (r : ℤ) = w + (r : ℤ) - 2 * (j : ℤ) + 2 * (j : ℤ) by ring)).toLinearMap)
      (monodromyPrimitiveSubmodule N hN w r)) := by
  have hW := isMonodromyWeightFiltration_monodromyWeightFiltration N hN w
  intro ⟨q₁, _⟩ ⟨q₂, _⟩ hq; apply Subtype.ext; apply (hW.bijective_graded r).1
  induction q₁ using Submodule.Quotient.induction_on with
  | _ x₁ =>
    induction q₂ using Submodule.Quotient.induction_on with
    | _ x₂ =>
      simp only [LinearMap.domRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        filtrationGradedCast_mk, monodromyGradedDescendMap_mk, Submodule.Quotient.eq] at hq
      have hpow := pow_apply_mem_filtration hW.map_mem (r - j) _
        (hq : (N ^ j) x₁.1 - (N ^ j) x₂.1 ∈
          monodromyWeightFiltration N hN w (w + (r : ℤ) - 2 * (j : ℤ) - 1))
      rw [monodromyGradedMap_mk, monodromyGradedMap_mk, Submodule.Quotient.eq]
      change (N ^ r) x₁.1 - (N ^ r) x₂.1 ∈ monodromyWeightFiltration N hN w (w - (r : ℤ) - 1)
      rw [show (N ^ r) x₁.1 - (N ^ r) x₂.1 = (N ^ (r - j)) ((N ^ j) x₁.1 - (N ^ j) x₂.1) by
        rw [← map_sub, ← map_sub, ← pow_add_ap, Nat.sub_add_cancel hjr]]
      rwa [show w + (r : ℤ) - 2 * (j : ℤ) - 1 - 2 * ((r - j : ℕ) : ℤ) = w - (r : ℤ) - 1 by
        rw [Nat.cast_sub hjr]; ring] at hpow

/-- The Lefschetz summand `N ^ j P_{k + 2j}` vanishes whenever `j < w - k`. -/
theorem monodromyLefschetzSummand_eq_bot_of_lt (N : V →ₗ[R] V) (hN : IsNilpotent N) (w k : ℤ)
    {j : ℕ} (hj : (j : ℤ) < w - k) : monodromyLefschetzSummand N hN w k j = ⊥ := by
  dsimp only [monodromyLefschetzSummand]; split_ifs with h
  · rw [eq_bot_iff]; rintro _ ⟨q, hq, rfl⟩
    refine Submodule.Quotient.induction_on _ q (fun x hq ↦ ?_) hq
    let r : ℕ := (k + 2 * (j : ℤ) - w).toNat; have hrj : r + 1 ≤ j := by dsimp only [r]; omega
    have hq' : (N ^ (r + 1)) x.1 ∈ monodromyWeightFiltration N hN w (w - (r : ℤ) - 2 - 1) := by
      have h1 : monodromyPrimitiveMap _ N _ w r (Submodule.Quotient.mk x) = 0 := hq
      rwa [monodromyPrimitiveMap_mk, Submodule.Quotient.mk_eq_zero] at h1
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, filtrationGradedCast_mk,
      monodromyGradedDescendMap_mk, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    have hpow := pow_apply_mem_filtration
      (isMonodromyWeightFiltration_monodromyWeightFiltration N hN w).map_mem (j - (r + 1)) _ hq'
    change (N ^ j) x.1 ∈ monodromyWeightFiltration N hN w (k - 1)
    rw [show (N ^ j) x.1 = (N ^ (j - (r + 1))) ((N ^ (r + 1)) x.1) by
      rw [← pow_add_ap, Nat.sub_add_cancel hrj]]
    rwa [show w - (r : ℤ) - 2 - 1 - 2 * ((j - (r + 1) : ℕ) : ℤ) = k - 1 by
      have hr : (r : ℤ) = k + 2 * (j : ℤ) - w := Int.toNat_of_nonneg (by omega)
      rw [Nat.cast_sub hrj]; push_cast; linarith] at hpow
  · rfl

private theorem monodromyLefschetzSummand_eq_map (N : V →ₗ[R] V) (hN : IsNilpotent N) (w k : ℤ)
    (j r : ℕ) (hr : w + (r : ℤ) = k + 2 * (j : ℤ)) :
    monodromyLefschetzSummand N hN w k j =
      (monodromyPrimitiveSubmodule N hN w r).map
        (monodromyGradedDescendMap N hN w k j ∘ₗ
          (filtrationGradedCast (monodromyWeightFiltration N hN w) hr).toLinearMap) := by
  have h1 : w ≤ k + 2 * (j : ℤ) := by omega
  dsimp only [monodromyLefschetzSummand]; simp only [h1, ↓reduceDIte]
  have aux : ∀ {a b : ℕ}, a = b → ∀ (ha : w + (a : ℤ) = k + 2 * (j : ℤ))
      (hb : w + (b : ℤ) = k + 2 * (j : ℤ)),
      (monodromyPrimitiveSubmodule N hN w a).map (monodromyGradedDescendMap N hN w k j ∘ₗ
        (filtrationGradedCast _ ha).toLinearMap) =
      (monodromyPrimitiveSubmodule N hN w b).map (monodromyGradedDescendMap N hN w k j ∘ₗ
        (filtrationGradedCast _ hb).toLinearMap) := by rintro a _ rfl _ _; rfl
  exact aux (by omega) _ hr

private theorem monodromyLefschetzSummand_zero_eq (N : V →ₗ[R] V) (hN : IsNilpotent N) (w : ℤ)
    (r : ℕ) :
    monodromyLefschetzSummand N hN w (w + (r : ℤ)) 0 = monodromyPrimitiveSubmodule N hN w r := by
  rw [monodromyLefschetzSummand_eq_map N hN w (w + (r : ℤ)) 0 r (by ring)]
  ext q; simp only [Submodule.mem_map]
  have hid : ∀ q', monodromyGradedDescendMap N hN w (w + (r : ℤ)) 0
      (filtrationGradedCast _ (by ring) q') = q' := fun q' ↦ Submodule.Quotient.induction_on _ q'
    fun x ↦ by rw [filtrationGradedCast_mk, monodromyGradedDescendMap_mk]; rfl
  exact ⟨fun ⟨_, hq', hq⟩ ↦ by rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hid] at hq
                               exact hq ▸ hq',
    fun hq ↦ ⟨q, hq, by rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hid]⟩⟩

private theorem monodromyLefschetzSummand_map_shift (N : V →ₗ[R] V) (hN : IsNilpotent N) (w : ℤ)
    {k₁ k₂ : ℤ} {j d : ℕ} (hk : k₁ = k₂ + 2 * (d : ℤ)) (h1 : w ≤ k₁ + 2 * (j : ℤ))
    (g : filtrationGraded (monodromyWeightFiltration N hN w) k₁ →ₗ[R]
      filtrationGraded (monodromyWeightFiltration N hN w) k₂)
    (hg : ∀ x : monodromyWeightFiltration N hN w k₁, g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(N ^ d) x.1, monodromyWeightFiltration_pow_mem N hN w k₂ d
        (hk ▸ x.2)⟩) :
    monodromyLefschetzSummand N hN w k₂ (j + d) =
      (monodromyLefschetzSummand N hN w k₁ j).map g := by
  let r : ℕ := (k₁ + 2 * (j : ℤ) - w).toNat
  have hr1 : w + (r : ℤ) = k₁ + 2 * (j : ℤ) := by dsimp only [r]; omega
  have hr2 : w + (r : ℤ) = k₂ + 2 * ((j + d : ℕ) : ℤ) := by push_cast; omega
  rw [monodromyLefschetzSummand_eq_map N hN w k₂ (j + d) r hr2,
    monodromyLefschetzSummand_eq_map N hN w k₁ j r hr1, ← Submodule.map_comp]
  rw [show monodromyGradedDescendMap N hN w k₂ (j + d) ∘ₗ (filtrationGradedCast _ hr2).toLinearMap =
      g ∘ₗ (monodromyGradedDescendMap N hN w k₁ j ∘ₗ (filtrationGradedCast _ hr1).toLinearMap) from
    LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, filtrationGradedCast_mk,
        monodromyGradedDescendMap_mk, hg]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (by
        change (N ^ (j + d)) x.1 = (N ^ d) ((N ^ j) x.1); rw [add_comm j d, pow_add_ap]))]

private theorem isInternal_monodromyLefschetzSummand_nonneg {N : V →ₗ[R] V} (hN : IsNilpotent N)
    (w : ℤ) : ∀ (m r : ℕ), (∀ j ≥ m, N ^ (r + j) = 0) →
      DirectSum.IsInternal (monodromyLefschetzSummand N hN w (w + (r : ℤ)))
  | 0, r, hzero => by
    have hW := isMonodromyWeightFiltration_monodromyWeightFiltration N hN w
    have hq0 : ∀ q : filtrationGraded (monodromyWeightFiltration N hN w) (w + (r : ℤ)), q = 0 :=
      fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr <|
        ((injective_monodromyGradedMap_iff hW.map_mem w r).mp (hW.bijective_graded r).1) x.1 x.2
          (by have h := hzero 0 (Nat.zero_le _); rw [add_zero] at h
              rw [show (N ^ r) x.1 = 0 by rw [h]; rfl]; exact Submodule.zero_mem _)
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_def.mpr fun j ↦ by
      rw [show monodromyLefschetzSummand N hN w (w + (r : ℤ)) j = ⊥ from eq_bot_iff.mpr fun q _ ↦
        (Submodule.mem_bot R).mpr (hq0 q)]; exact disjoint_bot_left)
      (eq_top_iff.mpr fun q _ ↦ by rw [hq0 q]; exact Submodule.zero_mem _)
  | m + 1, r, hzero => by
    let S := monodromyLefschetzSummand N hN w
    have hih := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      (isInternal_monodromyLefschetzSummand_nonneg hN w m (r + 2) fun j hj ↦ by
        rw [show r + 2 + j = r + (j + 2) by omega]; exact hzero (j + 2) (by omega))
    have hih' : iSupIndep (S (w + (r : ℤ) + 2 * ((1 : ℕ) : ℤ))) ∧
        ⨆ j, S (w + (r : ℤ) + 2 * ((1 : ℕ) : ℤ)) j = ⊤ := by
      dsimp only [S]
      rwa [show w + (r : ℤ) + 2 * ((1 : ℕ) : ℤ) = w + ((r + 2 : ℕ) : ℤ) by push_cast; ring]
    let stepMap := monodromyGradedDescendMap N hN w (w + (r : ℤ)) 1
    have hcompl := isCompl_monodromyPrimitive_range_step N hN w r
    have h0 : S (w + (r : ℤ)) 0 = monodromyPrimitiveSubmodule N hN w r :=
      monodromyLefschetzSummand_zero_eq N hN w r
    have hs : ∀ j, S (w + (r : ℤ)) (j + 1) = (S (w + (r : ℤ) + 2 * ((1 : ℕ) : ℤ)) j).map stepMap :=
      fun j ↦ monodromyLefschetzSummand_map_shift N hN w rfl (by omega) stepMap fun _ ↦ rfl
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_def.mpr fun j ↦ ?_) (eq_top_iff.mpr ?_)
    · cases j with
      | zero =>
        change Disjoint (S (w + (r : ℤ)) 0) _
        refine h0 ▸ hcompl.disjoint.mono_right (iSup₂_le fun i hi ↦ ?_)
        cases i with
        | zero => exact absurd rfl hi
        | succ i =>
          change S (w + (r : ℤ)) (i + 1) ≤ _; rw [hs i]; rintro _ ⟨a, _, rfl⟩; exact ⟨a, rfl⟩
      | succ j =>
        rw [disjoint_iff, eq_bot_iff]; rintro y ⟨hy1, hy2⟩
        have hsplit : (⨆ (i : ℕ) (_ : i ≠ j + 1), S (w + (r : ℤ)) i) ≤
            monodromyPrimitiveSubmodule N hN w r ⊔
              (⨆ (i : ℕ) (_ : i ≠ j), S (w + (r : ℤ) + 2 * ((1 : ℕ) : ℤ)) i).map stepMap :=
          iSup₂_le fun i hi ↦ match i with
            | 0 => h0 ▸ le_sup_left
            | i + 1 => le_trans (hs i ▸ Submodule.map_mono
                (le_iSup₂_of_le i (fun h ↦ hi (congrArg Nat.succ h)) le_rfl)) le_sup_right
        obtain ⟨p, hp, q, ⟨b, hb2, hb_eq⟩, rfl⟩ := Submodule.mem_sup.mp (hsplit hy2)
        have hy1' : p + q ∈ S (w + (r : ℤ)) (j + 1) := hy1
        rw [hs j] at hy1'; obtain ⟨a, ha1, ha_eq⟩ := hy1'
        have hp0 : p = 0 := (Submodule.mem_bot R).mp (hcompl.disjoint.le_bot
          ⟨hp, ⟨a - b, by rw [map_sub, ha_eq, hb_eq]; abel⟩⟩)
        rw [hp0, zero_add] at ha_eq ⊢
        obtain rfl := injective_monodromyGradedDescendMap_one N hN w r (ha_eq.trans hb_eq.symm)
        rw [← ha_eq, (Submodule.mem_bot R).mp (((iSupIndep_def.mp hih'.1) j).le_bot ⟨ha1, hb2⟩),
          map_zero]; exact Submodule.zero_mem _
    · rw [← hcompl.codisjoint.eq_top]; refine sup_le (h0 ▸ le_iSup (S (w + (r : ℤ))) 0) ?_
      rw [LinearMap.range_eq_map, ← hih'.2, Submodule.map_iSup]
      exact iSup_le fun j ↦ (hs j).symm ▸ le_iSup (S (w + (r : ℤ))) (j + 1)

/-- **Lefschetz Primitive Decomposition Theorem**: for every nilpotent endomorphism `N` over an
arbitrary ring `R` and every weight `k : ℤ`, `Gr_k^W = ⨁ j : ℕ, N ^ j P_{k + 2j}`. -/
theorem isInternal_monodromyLefschetzSummand (N : V →ₗ[R] V) (hN : IsNilpotent N) (w k : ℤ) :
    DirectSum.IsInternal (monodromyLefschetzSummand N hN w k) := by
  obtain ⟨d, hd⟩ := hN; by_cases hk : w ≤ k
  · rw [show k = w + ((k - w).toNat : ℤ) by omega]
    exact isInternal_monodromyLefschetzSummand_nonneg ⟨d, hd⟩ w d (k - w).toNat fun j hj ↦
      pow_zero_le hd (by omega)
  · let s : ℕ := (w - k).toNat; rw [show k = w - (s : ℤ) by dsimp only [s]; omega]
    let S := monodromyLefschetzSummand N ⟨d, hd⟩ w
    have hpos := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      (isInternal_monodromyLefschetzSummand_nonneg ⟨d, hd⟩ w d s fun j hj ↦
        pow_zero_le hd (by omega))
    let e := (isMonodromyWeightFiltration_monodromyWeightFiltration N ⟨d, hd⟩ w)
      |>.monodromyGradedEquiv s
    have hmap_eq : ∀ j : ℕ, S (w - (s : ℤ)) (j + s) = (S (w + (s : ℤ)) j).map e.toLinearMap :=
      fun j ↦ monodromyLefschetzSummand_map_shift N ⟨d, hd⟩ w (by ring) (by omega) e.toLinearMap
        fun x ↦ by simp only [e, LinearEquiv.coe_toLinearMap,
          IsMonodromyWeightFiltration.monodromyGradedEquiv_apply, monodromyGradedMap_mk]
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_def.mpr fun j ↦ ?_) (eq_top_iff.mpr fun y _ ↦ ?_)
    · change Disjoint (S (w - (s : ℤ)) j) (⨆ (i : ℕ) (_ : i ≠ j), S (w - (s : ℤ)) i)
      by_cases hjs : j < s
      · rw [show S (w - (s : ℤ)) j = ⊥ from monodromyLefschetzSummand_eq_bot_of_lt _ _ _ _
          (by omega)]; exact disjoint_bot_left
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + s := ⟨j - s, by omega⟩; rw [hmap_eq j']
        refine Disjoint.mono_right (c := (⨆ (i : ℕ) (_ : i ≠ j'), S (w + (s : ℤ)) i).map
            e.toLinearMap) (iSup₂_le fun i hi ↦ ?_) ?_
        · by_cases his : i < s
          · rw [show S (w - (s : ℤ)) i = ⊥ from monodromyLefschetzSummand_eq_bot_of_lt _ _ _ _
              (by omega)]; exact bot_le
          · obtain ⟨i', rfl⟩ : ∃ i', i = i' + s := ⟨i - s, by omega⟩; rw [hmap_eq i']
            exact Submodule.map_mono (le_iSup₂_of_le i' (fun h ↦ hi (by omega)) le_rfl)
        · rw [disjoint_iff, eq_bot_iff]; rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
          obtain rfl := e.injective hab.symm
          rw [(Submodule.mem_bot R).mp (((iSupIndep_def.mp hpos.1) j').le_bot ⟨ha, hb⟩), map_zero]
          exact Submodule.zero_mem _
    · have hmem : y ∈ (⨆ j : ℕ, S (w + (s : ℤ)) j).map e.toLinearMap :=
        ⟨e.symm y, hpos.2.symm ▸ Submodule.mem_top, e.apply_symm_apply y⟩
      rw [Submodule.map_iSup] at hmem
      exact (iSup_le fun j ↦ (hmap_eq j).symm ▸ le_iSup (S (w - (s : ℤ))) (j + s) :
        (⨆ j : ℕ, (S (w + (s : ℤ)) j).map e.toLinearMap) ≤ ⨆ j : ℕ, S (w - (s : ℤ)) j) hmem
end PrimitiveDecomposition
/-! ### 3. Compatibility with Polarizations (Skew-Adjoint Bilinear Forms) -/
section PolarizationCompatibility
universe u v
variable {K : Type u} {V : Type v} [CommRing K] [AddCommGroup V] [Module K V]
/-- A bilinear form `B` is **weight-`w` symmetric** when `B y x = (-1)^w * B x y`. -/
@[expose] def IsWeightSymmetric (B : LinearMap.BilinForm K V) (w : ℤ) : Prop :=
  ∀ x y : V, B y x = if Even w then B x y else -B x y

/-- An endomorphism `N` is **skew-adjoint** with respect to `B` when `B (N x) y + B x (N y) = 0`. -/
@[expose] def IsSkewAdjoint (B : LinearMap.BilinForm K V) (N : Module.End K V) : Prop :=
  ∀ x y : V, B (N x) y + B x (N y) = 0

private theorem nondegenerate_of_separatingLeft {B : LinearMap.BilinForm K V} {w : ℤ}
    (hsym : IsWeightSymmetric B w) (hL : B.SeparatingLeft) : B.Nondegenerate :=
  ⟨hL, fun y hy ↦ hL y fun x ↦ by rw [hsym x y, hy x]; split_ifs <;> simp⟩

/-- Iterated skew-adjointness: `B ((N ^ r) x) y = (-1)^r * B x ((N ^ r) y)`. -/
theorem bilinForm_pow_left {B : LinearMap.BilinForm K V} {N : Module.End K V}
    (hskew : IsSkewAdjoint B N) :
    ∀ (r : ℕ) (x y : V), B ((N ^ r) x) y = (-1 : K) ^ r * B x ((N ^ r) y)
  | 0, _, _ => by simp
  | r + 1, x, y => by
    rw [pow_succ_l, eq_neg_of_add_eq_zero_left (hskew ((N ^ r) x) y),
      bilinForm_pow_left hskew r x (N y), ← pow_succ_r, pow_succ]; ring

/-- **Orthogonality of the monodromy weight filtration** (Schmid 1973, Lemma 6.4):
for nilpotent `B`-skew-adjoint `N`, `B x y = 0` whenever `x ∈ W_k`, `y ∈ W_ℓ`, `k + ℓ < 2w`. -/
theorem bilinForm_eq_zero_of_add_lt_two_mul {B : LinearMap.BilinForm K V} {N : Module.End K V}
    (hN : IsNilpotent N) (hskew : IsSkewAdjoint B N) (w : ℤ) {k ℓ : ℤ} (hkl : k + ℓ < 2 * w)
    {x y : V} (hx : x ∈ monodromyWeightFiltration N hN w k)
    (hy : y ∈ monodromyWeightFiltration N hN w ℓ) : B x y = 0 := by
  rw [← monodromyConvolutionSubmodule_eq] at hx hy
  have hgen : ∀ (p₁ q₁ : ℕ), (q₁ : ℤ) - (p₁ : ℤ) ≤ k - w →
      ∀ u ∈ LinearMap.ker (N ^ (q₁ + 1)) ⊓ LinearMap.range (N ^ p₁),
        ∀ (p₂ q₂ : ℕ), (q₂ : ℤ) - (p₂ : ℤ) ≤ ℓ - w →
          ∀ v ∈ LinearMap.ker (N ^ (q₂ + 1)) ⊓ LinearMap.range (N ^ p₂), B u v = 0 := by
    intro p₁ q₁ h1 u ⟨hu_ker, hu_ran⟩ p₂ q₂ h2 v ⟨hv_ker, hv_ran⟩
    by_cases hcase : q₁ + 1 ≤ p₂
    · obtain ⟨z, rfl⟩ := hv_ran; have hcomm := bilinForm_pow_left hskew p₂ u z
      have hNu : (N ^ p₂) u = 0 := by
        rw [← Nat.add_sub_of_le hcase, add_comm (q₁ + 1), pow_add_ap,
          LinearMap.mem_ker.mp hu_ker, map_zero]
      have hsym : (-1 : K) ^ p₂ * B u ((N ^ p₂) z) = 0 := by rw [← hcomm, hNu, map_zero]; rfl
      have hmul : (-1 : K) ^ p₂ * ((-1 : K) ^ p₂ * B u ((N ^ p₂) z)) = 0 := by rw [hsym, mul_zero]
      rwa [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hmul
    · obtain ⟨z, rfl⟩ := hu_ran
      rw [bilinForm_pow_left hskew p₁ z v, show (N ^ p₁) v = 0 by
        rw [← Nat.add_sub_of_le (by omega : q₂ + 1 ≤ p₁), add_comm (q₂ + 1), pow_add_ap,
          LinearMap.mem_ker.mp hv_ker, map_zero], map_zero, mul_zero]
  exact (iSup₂_le fun p₁ q₁ ↦ iSup_le fun h1 u hu ↦
    (iSup₂_le fun p₂ q₂ ↦ iSup_le fun h2 v hv ↦ hgen p₁ q₁ h1 u hu p₂ q₂ h2 v hv :
      monodromyConvolutionSubmodule N w ℓ ≤ LinearMap.ker (B u)) hy :
    monodromyConvolutionSubmodule N w k ≤ LinearMap.ker (B.flip y)) hx

/-- `W_{2w - 1 - k}` is contained in the `B`-orthogonal complement of `W_k`. -/
theorem monodromyWeightFiltration_le_orthogonal {B : LinearMap.BilinForm K V} {N : Module.End K V}
    (hN : IsNilpotent N) (hskew : IsSkewAdjoint B N) (w k : ℤ) :
    monodromyWeightFiltration N hN w (2 * w - 1 - k) ≤
      B.orthogonal (monodromyWeightFiltration N hN w k) := fun _ hy _ hx ↦
  bilinForm_eq_zero_of_add_lt_two_mul hN hskew w (by omega) hx hy

/-- Induced bilinear pairing `Gr_k^W × Gr_{2w - k}^W → K` from an `N`-skew-adjoint form `B`. -/
@[expose] noncomputable def monodromyGradedPairing (B : LinearMap.BilinForm K V)
    {N : Module.End K V} (hN : IsNilpotent N) (hskew : IsSkewAdjoint B N) (w k : ℤ) :
    filtrationGraded (monodromyWeightFiltration N hN w) k →ₗ[K]
      filtrationGraded (monodromyWeightFiltration N hN w) (2 * w - k) →ₗ[K] K :=
  Submodule.liftQ _ (LinearMap.flip (Submodule.liftQ _ (LinearMap.flip (B.domRestrict₁₂
      (monodromyWeightFiltration N hN w k) (monodromyWeightFiltration N hN w (2 * w - k))))
    fun _ hy ↦ LinearMap.ext fun x ↦
      bilinForm_eq_zero_of_add_lt_two_mul hN hskew w (by omega) x.2 hy))
    fun _ hx ↦ LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun y ↦
      bilinForm_eq_zero_of_add_lt_two_mul hN hskew w (by omega) hx y.2

/-- Evaluation of `monodromyGradedPairing` on quotient classes. -/
theorem monodromyGradedPairing_mk (B : LinearMap.BilinForm K V) {N : Module.End K V}
    (hN : IsNilpotent N) (hskew : IsSkewAdjoint B N) (w k : ℤ)
    (x : monodromyWeightFiltration N hN w k) (y : monodromyWeightFiltration N hN w (2 * w - k)) :
    monodromyGradedPairing B hN hskew w k (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      B x.1 y.1 := by rfl

/-- The induced bilinear form `Q_r(x, y) = B̄(x, N ^ r y)` on `Gr_{w + r}^W`. -/
@[expose] noncomputable def monodromyPolarizedForm (B : LinearMap.BilinForm K V)
    {N : Module.End K V} (hN : IsNilpotent N) (hskew : IsSkewAdjoint B N) (w : ℤ) (r : ℕ) :
    LinearMap.BilinForm K (filtrationGraded (monodromyWeightFiltration N hN w) (w + (r : ℤ))) :=
  (monodromyGradedPairing B hN hskew w (w + (r : ℤ))).compl₂
    ((filtrationGradedCast (monodromyWeightFiltration N hN w)
        (show w - (r : ℤ) = 2 * w - (w + (r : ℤ)) by omega)).toLinearMap ∘ₗ
      monodromyGradedMap (monodromyWeightFiltration N hN w) N
        (fun k _ hx ↦ monodromyWeightFiltration_map_mem N hN w k hx) w r)

/-- Evaluation of `monodromyPolarizedForm` on quotient classes. -/
theorem monodromyPolarizedForm_mk (B : LinearMap.BilinForm K V) {N : Module.End K V}
    (hN : IsNilpotent N) (hskew : IsSkewAdjoint B N) (w : ℤ) (r : ℕ)
    (x y : monodromyWeightFiltration N hN w (w + (r : ℤ))) :
    monodromyPolarizedForm B hN hskew w r (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      B x.1 ((N ^ r) y.1) := by
  simp only [monodromyPolarizedForm, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, monodromyGradedMap_mk, filtrationGradedCast_mk,
    monodromyGradedPairing_mk]

/-- **Weight-`(w + r)` symmetry parity**: `Q_r` on `Gr_{w + r}^W` is `(-1)^(w + r)`-symmetric. -/
theorem isWeightSymmetric_monodromyPolarizedForm {B : LinearMap.BilinForm K V}
    {N : Module.End K V} (hN : IsNilpotent N) (hskew : IsSkewAdjoint B N) {w : ℤ}
    (hsym : IsWeightSymmetric B w) (r : ℕ) :
    IsWeightSymmetric (monodromyPolarizedForm B hN hskew w r) (w + (r : ℤ)) := fun q₁ q₂ ↦
  Submodule.Quotient.induction_on _ q₁ fun x ↦ Submodule.Quotient.induction_on _ q₂ fun y ↦ by
    rw [monodromyPolarizedForm_mk, monodromyPolarizedForm_mk, hsym ((N ^ r) x.1) y.1,
      bilinForm_pow_left hskew r x.1 y.1]
    have hpe : ∀ t : ℕ, (-1 : K) ^ (t + t) = 1 := fun t ↦ by
      rw [show t + t = 2 * t by ring, pow_mul, neg_one_sq, one_pow]
    have hpo : ∀ t : ℕ, (-1 : K) ^ (2 * t + 1) = -1 := fun t ↦ by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rcases Int.even_or_odd w with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · simp only [show Even (a + a) from ⟨a, rfl⟩, show Even (a + a + ((t + t : ℕ) : ℤ)) from
        ⟨a + t, by push_cast; ring⟩, hpe t, ↓reduceIte, one_mul]
    · simp only [show Even (a + a) from ⟨a, rfl⟩, show ¬ Even (a + a + ((2 * t + 1 : ℕ) : ℤ)) from
        fun ⟨k, hk⟩ ↦ by omega, hpo t, ↓reduceIte, neg_one_mul]
    · simp only [show ¬ Even (2 * a + 1) from fun ⟨k, hk⟩ ↦ by omega, show ¬ Even (2 * a + 1 +
        ((t + t : ℕ) : ℤ)) from fun ⟨k, hk⟩ ↦ by omega, hpe t, ↓reduceIte, one_mul]
    · simp only [show ¬ Even (2 * a + 1) from fun ⟨k, hk⟩ ↦ by omega, show Even (2 * a + 1 +
        ((2 * t + 1 : ℕ) : ℤ)) from ⟨a + t + 1, by push_cast; ring⟩, hpo t, ↓reduceIte, neg_one_mul,
        neg_neg]

/-- **Orthogonality of primitive classes and `im(N)` under `Q_r`**. -/
theorem monodromyPolarizedForm_eq_zero_of_primitive_of_range {B : LinearMap.BilinForm K V}
    {N : Module.End K V} (hN : IsNilpotent N) (hskew : IsSkewAdjoint B N) (w : ℤ) (r : ℕ)
    {q₁ q₂ : filtrationGraded (monodromyWeightFiltration N hN w) (w + (r : ℤ))}
    (hq₁ : q₁ ∈ monodromyPrimitiveSubmodule N hN w r)
    (hq₂ : q₂ ∈ LinearMap.range (monodromyGradedDescendMap N hN w (w + (r : ℤ)) 1)) :
    monodromyPolarizedForm B hN hskew w r q₁ q₂ = 0 := by
  obtain ⟨q₃, rfl⟩ := hq₂; refine Submodule.Quotient.induction_on _ q₁ (fun x hq₁ ↦
    Submodule.Quotient.induction_on _ q₃ fun z ↦ ?_) hq₁
  have hq₁' : (N ^ (r + 1)) x.1 ∈ monodromyWeightFiltration N hN w (w - (r : ℤ) - 2 - 1) := by
    have h1 : monodromyPrimitiveMap _ N _ w r (Submodule.Quotient.mk x) = 0 := hq₁
    rwa [monodromyPrimitiveMap_mk, Submodule.Quotient.mk_eq_zero] at h1
  rw [monodromyGradedDescendMap_mk, monodromyPolarizedForm_mk]
  change B x.1 ((N ^ r) ((N ^ 1) z.1)) = 0; rw [pow_one, ← pow_succ_r]
  have hcomm := bilinForm_pow_left hskew (r + 1) x.1 z.1
  rw [bilinForm_eq_zero_of_add_lt_two_mul hN hskew w (by push_cast; omega) hq₁' z.2] at hcomm
  have hmul : (-1 : K) ^ (r + 1) * ((-1 : K) ^ (r + 1) * B x.1 ((N ^ (r + 1)) z.1)) = 0 := by
    rw [← hcomm, mul_zero]
  rwa [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hmul
section FieldOrthogonal
variable {F : Type u} [Field F] [Module F V]
private theorem finrank_submod_congr {A B : Submodule F V} (h : A = B) :
    Module.finrank F A = Module.finrank F B := by subst h; rfl
variable [FiniteDimensional F V]
private theorem finrank_monodromyWeightFiltration_sum {N : Module.End F V} (hN : IsNilpotent N)
    (w k : ℤ) : Module.finrank F (monodromyWeightFiltration N hN w k) +
      Module.finrank F (monodromyWeightFiltration N hN w (2 * w - 1 - k)) = Module.finrank F V := by
  obtain ⟨d, hd⟩ := hN; have hW := isMonodromyWeightFiltration_monodromyWeightFiltration N ⟨d, hd⟩ w
  let W := monodromyWeightFiltration N ⟨d, hd⟩ w
  let s : ℤ → ℕ := fun m ↦ Module.finrank F (W m) + Module.finrank F (W (2 * w - 1 - m))
  have hstep : ∀ m : ℤ, Module.finrank F (W m) =
      Module.finrank F (W (m - 1)) + Module.finrank F (filtrationGraded W m) := fun m ↦ by
    have hq := Submodule.finrank_quotient_add_finrank ((W (m - 1)).submoduleOf (W m))
    have hmap : ((W (m - 1)).submoduleOf (W m)).map (W m).subtype = W (m - 1) := by
      rw [Submodule.submoduleOf, Submodule.map_comap_eq, Submodule.range_subtype,
        inf_eq_right.mpr (hW.monotone (by omega))]
    rw [← Submodule.finrank_map_subtype_eq, hmap, add_comm] at hq; exact hq.symm
  have hshift : ∀ m : ℤ, s (m + 1) = s m := fun m ↦ by
    dsimp only [s]; have h1 := hstep (m + 1)
    rw [finrank_submod_congr (congrArg W (add_sub_cancel_right m 1))] at h1
    have h2 := hstep (2 * w - 1 - m)
    rw [finrank_submod_congr (congrArg W (show 2 * w - 1 - m - 1 = 2 * w - 1 - (m + 1) by omega))]
      at h2
    have h3 : Module.finrank F (filtrationGraded W (m + 1)) =
        Module.finrank F (filtrationGraded W (2 * w - 1 - m)) := by
      by_cases hm : w ≤ m + 1
      · rw [show m + 1 = w + ((m + 1 - w).toNat : ℤ) by omega,
          show 2 * w - 1 - m = w - ((m + 1 - w).toNat : ℤ) by omega]
        exact (hW.monodromyGradedEquiv (m + 1 - w).toNat).finrank_eq
      · rw [show m + 1 = w - ((w - (m + 1)).toNat : ℤ) by omega,
          show 2 * w - 1 - m = w + ((w - (m + 1)).toNat : ℤ) by omega]
        exact (hW.monodromyGradedEquiv (w - (m + 1)).toNat).finrank_eq.symm
    omega
  have hconst : ∀ (n : ℕ) (m : ℤ), s (m + (n : ℤ)) = s m := fun n ↦ by
    induction n with
    | zero => intro m; rw [Nat.cast_zero, add_zero]
    | succ n ih => intro m; rw [show m + ((n + 1 : ℕ) : ℤ) = (m + (n : ℤ)) + 1 by push_cast; ring,
        hshift, ih]
  have hbase : s (w + (d : ℤ)) = Module.finrank F V := by
    dsimp only [s]; rw [finrank_submod_congr (monodromyWeightFiltration_eq_top_of_pow_eq_zero
        ⟨d, hd⟩ hd w (by omega)), finrank_submod_congr
      (monodromyWeightFiltration_eq_bot_of_pow_eq_zero ⟨d, hd⟩ hd w (by omega)),
      finrank_top, finrank_bot, add_zero]
  change s k = Module.finrank F V; by_cases hkd : k ≤ w + (d : ℤ)
  · have h := hconst (w + (d : ℤ) - k).toNat k
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at h; exact h.symm.trans hbase
  · have h := hconst (k - (w + (d : ℤ))).toNat (w + (d : ℤ))
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at h; exact h.trans hbase

/-- **Exact orthogonal complement theorem**: `B.orthogonal (W_k) = W_{2w - 1 - k}`. -/
theorem orthogonal_monodromyWeightFiltration {B : LinearMap.BilinForm F V} {N : Module.End F V}
    (hN : IsNilpotent N) (hB : B.Nondegenerate) (hskew : IsSkewAdjoint B N) (w k : ℤ) :
    B.orthogonal (monodromyWeightFiltration N hN w k) =
      monodromyWeightFiltration N hN w (2 * w - 1 - k) := by
  refine (Submodule.eq_of_le_of_finrank_eq (monodromyWeightFiltration_le_orthogonal hN hskew w k)
    ?_).symm
  have h1 := LinearMap.BilinForm.finrank_orthogonal hB (monodromyWeightFiltration N hN w k)
  have h2 := finrank_monodromyWeightFiltration_sum hN w k; omega

/-- **Nondegeneracy of the graded pairing** `Gr_k^W × Gr_{2w - k}^W → F`. -/
theorem monodromyGradedPairing_nondegenerate {B : LinearMap.BilinForm F V} {N : Module.End F V}
    (hN : IsNilpotent N) (hB : B.Nondegenerate) {w : ℤ} (hsym : IsWeightSymmetric B w)
    (hskew : IsSkewAdjoint B N) (k : ℤ)
    {q : filtrationGraded (monodromyWeightFiltration N hN w) k}
    (hq : ∀ q', monodromyGradedPairing B hN hskew w k q q' = 0) : q = 0 := by
  refine Submodule.Quotient.induction_on _ q (fun x hq ↦ ?_) hq; rw [Submodule.Quotient.mk_eq_zero]
  have hmem_orth : x.1 ∈ B.orthogonal (monodromyWeightFiltration N hN w (2 * w - k)) := by
    intro y hy
    have hxy : B x.1 y = 0 := by
      simpa only [monodromyGradedPairing_mk] using hq (Submodule.Quotient.mk ⟨y, hy⟩)
    rw [hsym x.1 y, hxy]; split_ifs <;> simp
  rw [orthogonal_monodromyWeightFiltration hN hB hskew w (2 * w - k)] at hmem_orth
  rwa [show 2 * w - 1 - (2 * w - k) = k - 1 by omega] at hmem_orth

/-- **Nondegeneracy of `monodromyPolarizedForm` on `Gr_{w + r}^W`**. -/
theorem monodromyPolarizedForm_nondegenerate {B : LinearMap.BilinForm F V} {N : Module.End F V}
    (hN : IsNilpotent N) (hB : B.Nondegenerate) {w : ℤ} (hsym : IsWeightSymmetric B w)
    (hskew : IsSkewAdjoint B N) (r : ℕ) :
    (monodromyPolarizedForm B hN hskew w r).Nondegenerate := by
  refine nondegenerate_of_separatingLeft (isWeightSymmetric_monodromyPolarizedForm hN hskew hsym r)
    fun q hq ↦ monodromyGradedPairing_nondegenerate hN hB hsym hskew (w + (r : ℤ)) fun q' ↦ ?_
  have hW := isMonodromyWeightFiltration_monodromyWeightFiltration N hN w
  let ecast := filtrationGradedCast (monodromyWeightFiltration N hN w)
    (show w - (r : ℤ) = 2 * w - (w + (r : ℤ)) by omega)
  obtain ⟨y, hy⟩ := (hW.bijective_graded r).2 (ecast.symm q'); have hval := hq y
  simp only [monodromyPolarizedForm, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap] at hval
  change monodromyGradedPairing B hN hskew w (w + (r : ℤ)) q (ecast _) = 0 at hval
  rwa [hy, LinearEquiv.apply_symm_apply] at hval

/-- **Nondegeneracy of the polarized form restricted to primitive classes `P_{w + r}`**. -/
theorem monodromyPolarizedForm_primitive_nondegenerate {B : LinearMap.BilinForm F V}
    {N : Module.End F V} (hN : IsNilpotent N) (hB : B.Nondegenerate) {w : ℤ}
    (hsym : IsWeightSymmetric B w) (hskew : IsSkewAdjoint B N) (r : ℕ) :
    ((monodromyPolarizedForm B hN hskew w r).restrict
      (monodromyPrimitiveSubmodule N hN w r)).Nondegenerate := by
  refine nondegenerate_of_separatingLeft
    (fun ⟨x, _⟩ ⟨y, _⟩ ↦ isWeightSymmetric_monodromyPolarizedForm hN hskew hsym r x y)
    fun ⟨x, hx⟩ h0 ↦ Subtype.ext <|
      (monodromyPolarizedForm_nondegenerate hN hB hsym hskew r).1 x fun y ↦ ?_
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp
    ((isCompl_monodromyPrimitive_range_step N hN w r).codisjoint.eq_top.symm ▸ Submodule.mem_top :
      y ∈ monodromyPrimitiveSubmodule N hN w r ⊔
        LinearMap.range (monodromyGradedDescendMap N hN w (w + (r : ℤ)) 1))
  have h1 : monodromyPolarizedForm B hN hskew w r x y₁ = 0 := h0 ⟨y₁, hy₁⟩
  rw [map_add, h1, monodromyPolarizedForm_eq_zero_of_primitive_of_range hN hskew w r hx hy₂,
    add_zero]
end FieldOrthogonal
end PolarizationCompatibility
/-! ### 4. Compatibility with `sl₂`-Triples -/
section Sl2Triples
universe u v
/-- Pure-data bundle `(N, Y, N⁺)` of three endomorphisms of `V`. -/
structure EndTriple (R : Type u) (V : Type v) [Semiring R] [AddCommMonoid V] [Module R V] where
  /-- Lowering operator `N` (shifts weight by `-2`). -/
  N : Module.End R V
  /-- Semisimple weight operator `Y` (acts as `k - w` on weight `k`). -/
  Y : Module.End R V
  /-- Raising operator `N⁺` (shifts weight by `+2`). -/
  Nplus : Module.End R V
section Sl2Ring
variable {R : Type u} {V : Type v} [Ring R] [AddCommGroup V] [Module R V]
/-- Standard `sl₂`-commutation relations `[Y, N] = -2 • N`, `[Y, N⁺] = 2 • N⁺`, `[N⁺, N] = Y`. -/
@[expose] def IsSl2Triple (t : EndTriple R V) : Prop :=
  ⁅t.Y, t.N⁆ = (-2 : ℤ) • t.N ∧ ⁅t.Y, t.Nplus⁆ = (2 : ℤ) • t.Nplus ∧ ⁅t.Nplus, t.N⁆ = t.Y

/-- Dual triple `(N⁺, -Y, N)`. -/
@[expose] def EndTriple.dual (t : EndTriple R V) : EndTriple R V := ⟨t.Nplus, -t.Y, t.N⟩

/-- The dual of an `sl₂`-triple is again an `sl₂`-triple. -/
theorem IsSl2Triple.dual {t : EndTriple R V} (ht : IsSl2Triple t) : IsSl2Triple t.dual := by
  rcases ht with ⟨h1, h2, h3⟩
  exact ⟨by change (-t.Y) * t.Nplus - t.Nplus * (-t.Y) = (-2 : ℤ) • t.Nplus
            rw [neg_mul, mul_neg, sub_neg_eq_add, neg_zsmul, ← h2]; change _ = -(t.Y * t.Nplus - _)
            abel,
    by change (-t.Y) * t.N - t.N * (-t.Y) = (2 : ℤ) • t.N
       rw [neg_mul, mul_neg, sub_neg_eq_add,
         show (2 : ℤ) • t.N = -((-2 : ℤ) • t.N) by rw [← neg_zsmul, neg_neg], ← h1]
       change _ = -(t.Y * t.N - _); abel,
    by change t.N * t.Nplus - t.Nplus * t.N = -t.Y; rw [← h3]; change _ = -(t.Nplus * t.N - _)
       abel⟩

/-- Componentwise sum `(N₁ + N₂, Y₁ + Y₂, N₁⁺ + N₂⁺)` of two endomorphism triples. -/
@[expose] def EndTriple.add (t₁ t₂ : EndTriple R V) : EndTriple R V :=
  ⟨t₁.N + t₂.N, t₁.Y + t₂.Y, t₁.Nplus + t₂.Nplus⟩

/-- Pairwise commutation of two endomorphism triples. -/
@[expose] def CommuteTriples (t₁ t₂ : EndTriple R V) : Prop :=
  Commute t₁.N t₂.N ∧ Commute t₁.N t₂.Y ∧ Commute t₁.N t₂.Nplus ∧
  Commute t₁.Y t₂.N ∧ Commute t₁.Y t₂.Y ∧ Commute t₁.Y t₂.Nplus ∧
  Commute t₁.Nplus t₂.N ∧ Commute t₁.Nplus t₂.Y ∧ Commute t₁.Nplus t₂.Nplus

private theorem lie_add_add_of_commute {a₁ a₂ b₁ b₂ : Module.End R V}
    (h12 : Commute a₁ b₂) (h21 : Commute a₂ b₁) : ⁅a₁ + a₂, b₁ + b₂⁆ = ⁅a₁, b₁⁆ + ⁅a₂, b₂⁆ := by
  change (a₁ + a₂) * (b₁ + b₂) - (b₁ + b₂) * (a₁ + a₂) = (a₁ * b₁ - b₁ * a₁) + (a₂ * b₂ - b₂ * a₂)
  rw [mul_add, add_mul, add_mul, mul_add, add_mul, add_mul, h12.eq, h21.eq]; abel

/-- The sum of two commuting `sl₂`-triples is an `sl₂`-triple. -/
theorem IsSl2Triple.add_of_commute {t₁ t₂ : EndTriple R V} (h₁ : IsSl2Triple t₁)
    (h₂ : IsSl2Triple t₂) (hc : CommuteTriples t₁ t₂) : IsSl2Triple (t₁.add t₂) := by
  rcases h₁ with ⟨a1, a2, a3⟩; rcases h₂ with ⟨b1, b2, b3⟩
  rcases hc with ⟨_, cNY, cNNp, cYN, _, cYNp, cNpN, cNpY, _⟩
  exact ⟨by rw [EndTriple.add, lie_add_add_of_commute cYN cNY.symm, a1, b1, smul_add],
    by rw [EndTriple.add, lie_add_add_of_commute cYNp cNpY.symm, a2, b2, smul_add],
    by rw [EndTriple.add, lie_add_add_of_commute cNpN cNNp.symm, a3, b3]⟩

/-- Iterated `sl₂` commutator formula: `[N⁺, N ^ (m + 1)] = (m + 1) • N ^ m * (Y - m • 1)`. -/
theorem IsSl2Triple.lie_Nplus_pow_N {t : EndTriple R V} (ht : IsSl2Triple t) :
    ∀ m : ℕ, ⁅t.Nplus, t.N ^ (m + 1)⁆ =
      ((m + 1 : ℕ) : ℤ) • (t.N ^ m * (t.Y - (m : ℤ) • (1 : Module.End R V)))
  | 0 => by simp [ht.2.2]
  | m + 1 => by
    have hYN : t.Y * t.N = t.N * (t.Y - (2 : ℤ) • 1) := by
      rw [mul_sub, mul_smul_comm, mul_one, sub_eq_add_neg, ← neg_zsmul]
      exact sub_eq_iff_eq_add'.mp (ht.1 : t.Y * t.N - t.N * t.Y = (-2 : ℤ) • t.N)
    have hstep : ⁅t.Nplus, t.N ^ (m + 2)⁆ =
        ⁅t.Nplus, t.N ^ (m + 1)⁆ * t.N + t.N ^ (m + 1) * ⁅t.Nplus, t.N⁆ := by
      change t.Nplus * (t.N ^ (m + 1) * t.N) - (t.N ^ (m + 1) * t.N) * t.Nplus =
        (t.Nplus * t.N ^ (m + 1) - t.N ^ (m + 1) * t.Nplus) * t.N +
          t.N ^ (m + 1) * (t.Nplus * t.N - t.N * t.Nplus); noncomm_ring
    rw [hstep, ht.lie_Nplus_pow_N m, ht.2.2, smul_mul_assoc, mul_assoc, sub_mul, hYN,
      smul_mul_assoc, one_mul, mul_sub, ← mul_assoc, mul_smul_comm, ← pow_succ, mul_sub,
      mul_smul_comm, mul_one, mul_sub, mul_smul_comm, mul_one, smul_sub, smul_sub, smul_sub,
      smul_smul, smul_smul, smul_smul, sub_sub, sub_add_eq_add_sub,
      show ((m + 1 : ℕ) : ℤ) • (t.N ^ (m + 1) * t.Y) + t.N ^ (m + 1) * t.Y =
        ((m + 2 : ℕ) : ℤ) • (t.N ^ (m + 1) * t.Y) by
          rw [show ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring, add_zsmul,
            one_zsmul],
      show (((m + 1 : ℕ) : ℤ) * 2) • t.N ^ (m + 1) +
        (((m + 1 : ℕ) : ℤ) * (m : ℤ)) • t.N ^ (m + 1) =
        (((m + 2 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) • t.N ^ (m + 1) by
          rw [← add_zsmul]; congr 1; push_cast; ring]
end Sl2Ring
section Sl2CommRing
variable {K : Type u} {V : Type v} [CommRing K] [AddCommGroup V] [Module K V]
/-- The weight-`k` eigenspace `ker(Y - (k - w) • id)` of `Y` centered at `w`. -/
@[expose] def weightEigenspace (Y : Module.End K V) (w k : ℤ) : Submodule K V :=
  Module.End.eigenspace Y ((k - w : ℤ) : K)

/-- Membership criterion for `weightEigenspace`. -/
theorem mem_weightEigenspace_iff {Y : Module.End K V} {w k : ℤ} {x : V} :
    x ∈ weightEigenspace Y w k ↔ Y x = ((k - w : ℤ) : K) • x := by
  rw [weightEigenspace, Module.End.mem_eigenspace_iff]

/-- Predicate that `V` is spanned by the integer weight eigenspaces of `Y` centered at `w`. -/
@[expose] def IsWeightSplit (Y : Module.End K V) (w : ℤ) : Prop := ⨆ k, weightEigenspace Y w k = ⊤

/-- The increasing weight filtration `W_k(Y, w) = ⨆_{j ≤ k} V_j` determined by `Y`. -/
@[expose] def sl2WeightFiltration (Y : Module.End K V) (w k : ℤ) : Submodule K V :=
  ⨆ (j : ℤ) (_ : j ≤ k), weightEigenspace Y w j

/-- `weightEigenspace Y w k` is contained in `sl2WeightFiltration Y w k`. -/
theorem weightEigenspace_le_sl2Weight (Y : Module.End K V) (w k : ℤ) :
    weightEigenspace Y w k ≤ sl2WeightFiltration Y w k :=
  le_iSup_of_le k (le_iSup_of_le le_rfl le_rfl)

/-- `sl2WeightFiltration Y w` is monotone. -/
theorem sl2WeightFiltration_monotone (Y : Module.End K V) (w : ℤ) :
    Monotone (sl2WeightFiltration Y w) := fun _ _ h ↦
  iSup_mono fun _ ↦ iSup_le fun hj ↦ le_iSup_of_le (hj.trans h) le_rfl

/-- For an `sl₂`-triple, `N` maps `V_k` into `V_{k - 2}`. -/
theorem IsSl2Triple.N_mem_weightEigenspace {t : EndTriple K V} (ht : IsSl2Triple t) {w k : ℤ}
    {x : V} (hx : x ∈ weightEigenspace t.Y w k) : t.N x ∈ weightEigenspace t.Y w (k - 2) := by
  rw [mem_weightEigenspace_iff] at hx ⊢
  have h1 : t.Y (t.N x) - t.N (t.Y x) = (-2 : ℤ) • t.N x := DFunLike.congr_fun ht.1 x
  rw [sub_eq_iff_eq_add'.mp h1, hx, map_smul, ← Int.cast_smul_eq_zsmul K, ← add_smul]
  congr 1; push_cast; ring

/-- For an `sl₂`-triple, `N⁺` maps `V_k` into `V_{k + 2}`. -/
theorem IsSl2Triple.Nplus_mem_weightEigenspace {t : EndTriple K V} (ht : IsSl2Triple t) {w k : ℤ}
    {x : V} (hx : x ∈ weightEigenspace t.Y w k) : t.Nplus x ∈ weightEigenspace t.Y w (k + 2) := by
  rw [mem_weightEigenspace_iff] at hx ⊢
  have h1 : t.Y (t.Nplus x) - t.Nplus (t.Y x) = (2 : ℤ) • t.Nplus x := DFunLike.congr_fun ht.2.1 x
  rw [sub_eq_iff_eq_add'.mp h1, hx, map_smul, ← Int.cast_smul_eq_zsmul K, ← add_smul]
  congr 1; push_cast; ring

/-- **Trace vanishing for `sl₂`-triples**: `tr(Y) = 0`. -/
theorem IsSl2Triple.trace_Y_eq_zero {t : EndTriple K V} (ht : IsSl2Triple t) :
    LinearMap.trace K V t.Y = 0 := by
  rw [← ht.2.2]; change LinearMap.trace K V (t.Nplus * t.N - t.N * t.Nplus) = 0
  rw [map_sub, LinearMap.trace_mul_comm, sub_self]

private theorem pow_N_mem_weightEigenspace {t : EndTriple K V} (ht : IsSl2Triple t) (w : ℤ) :
    ∀ (r : ℕ) (k : ℤ) {x : V}, x ∈ weightEigenspace t.Y w k →
      (t.N ^ r) x ∈ weightEigenspace t.Y w (k - 2 * (r : ℤ))
  | 0, _, _, hx => by simpa using hx
  | r + 1, k, _, hx => by
    rw [pow_succ_l, show k - 2 * ((r + 1 : ℕ) : ℤ) = k - 2 * (r : ℤ) - 2 by push_cast; ring]
    exact ht.N_mem_weightEigenspace (pow_N_mem_weightEigenspace ht w r k hx)

private theorem mem_weightEigenspace_dual {t : EndTriple K V} {w k : ℤ} {x : V} :
    x ∈ weightEigenspace t.dual.Y (-w) (-k) ↔ x ∈ weightEigenspace t.Y w k := by
  simp only [mem_weightEigenspace_iff]; change (-t.Y) x = _ ↔ _
  rw [LinearMap.neg_apply, neg_eq_iff_eq_neg, ← neg_smul]
  constructor <;> intro h <;> rw [h] <;> congr 1 <;> push_cast <;> ring

private theorem isWeightSplit_dual {t : EndTriple K V} {w : ℤ} (hsplit : IsWeightSplit t.Y w) :
    IsWeightSplit t.dual.Y (-w) := by
  rw [IsWeightSplit, eq_top_iff, ← hsplit]
  exact iSup_le fun k ↦ le_iSup_of_le (-k) fun _ hx ↦ mem_weightEigenspace_dual.mpr hx

private theorem sl2_pow_Nplus_eq_zero_of_pow_N {t : EndTriple K V} (ht : IsSl2Triple t) {w : ℤ}
    {r : ℕ} {v : V} (hv : v ∈ weightEigenspace t.Y w (w + (r : ℤ)))
    (hNr1 : (t.N ^ (r + 1)) v = 0) : (t.N ^ (r + 2)) (t.Nplus v) = 0 := by
  have hYv : t.Y v = (r : K) • v := by
    have h := mem_weightEigenspace_iff.mp hv; rw [add_sub_cancel_left] at h; exact_mod_cast h
  have hcm := DFunLike.congr_fun (ht.lie_Nplus_pow_N (r + 1)) v
  change t.Nplus ((t.N ^ (r + 2)) v) - (t.N ^ (r + 2)) (t.Nplus v) =
    ((r + 2 : ℕ) : ℤ) • (t.N ^ (r + 1)) (t.Y v - ((r + 1 : ℕ) : ℤ) • v) at hcm
  have hsub : t.Y v - ((r + 1 : ℕ) : ℤ) • v = (-1 : K) • v := by
    rw [hYv, ← Int.cast_smul_eq_zsmul K, ← sub_smul]; congr 1; push_cast; ring
  rw [pow_succ_l, hNr1, map_zero, map_zero, zero_sub, hsub, map_smul, hNr1, smul_zero, smul_zero,
    neg_eq_zero] at hcm; exact hcm
end Sl2CommRing
section Sl2SplittingField
variable {K : Type u} {V : Type v} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
/-- **Polarized `sl₂`-orthogonality**: `B(V_k, V_ℓ) = 0` for `B`-skew-adjoint `Y` and `k+ℓ ≠ 2w`. -/
theorem bilinForm_eq_zero_of_mem_weightEigenspace {B : LinearMap.BilinForm K V} {Y : Module.End K V}
    (hskew : IsSkewAdjoint B Y) {w k ℓ : ℤ} (hkl : k + ℓ ≠ 2 * w) {x y : V}
    (hx : x ∈ weightEigenspace Y w k) (hy : y ∈ weightEigenspace Y w ℓ) : B x y = 0 := by
  rw [mem_weightEigenspace_iff] at hx hy; have h0 := hskew x y
  rw [hx, hy, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← add_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left fun h ↦ by
    rw [← Int.cast_add, Int.cast_eq_zero] at h; omega

/-- Independence of integer weight eigenspaces in characteristic zero. -/
theorem iSupIndep_weightEigenspace (Y : Module.End K V) (w : ℤ) :
    iSupIndep (weightEigenspace Y w) :=
  Y.eigenspaces_iSupIndep.comp fun a b hab ↦ by
    have : (a - w : ℤ) = b - w := Int.cast_injective hab; omega

/-- Internal direct sum decomposition `V = ⨁ k : ℤ, V_k` for a weight-split operator. -/
theorem isInternal_weightEigenspace {Y : Module.End K V} {w : ℤ} (hsplit : IsWeightSplit Y w) :
    DirectSum.IsInternal (weightEigenspace Y w) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightEigenspace Y w) hsplit

/-- Canonical isomorphism `V_k ≃ₗ[K] Gr_k^{W(Y, w)}`. -/
@[expose] noncomputable def sl2GradedEquiv (Y : Module.End K V) (w k : ℤ) :
    weightEigenspace Y w k ≃ₗ[K] filtrationGraded (sl2WeightFiltration Y w) k :=
  LinearEquiv.ofBijective (((sl2WeightFiltration Y w (k - 1)).submoduleOf
      (sl2WeightFiltration Y w k)).mkQ ∘ₗ Submodule.inclusion (weightEigenspace_le_sl2Weight Y w k))
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
      have hx_prev : x.1 ∈ sl2WeightFiltration Y w (k - 1) :=
        (Submodule.Quotient.mk_eq_zero ((sl2WeightFiltration Y w (k - 1)).submoduleOf
          (sl2WeightFiltration Y w k))).mp (LinearMap.mem_ker.mp hx)
      have hdisj : Disjoint (weightEigenspace Y w k) (sl2WeightFiltration Y w (k - 1)) :=
        (iSupIndep_def.mp (iSupIndep_weightEigenspace Y w) k).mono_right
          (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (by omega : j ≠ k) le_rfl)
      exact (Submodule.mem_bot K).mpr <| Subtype.ext ((Submodule.mem_bot K).mp
        (hdisj.le_bot ⟨x.2, hx_prev⟩)),
    fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
      have hsup : sl2WeightFiltration Y w k =
          sl2WeightFiltration Y w (k - 1) ⊔ weightEigenspace Y w k :=
        le_antisymm (iSup₂_le fun j hj ↦ by
          by_cases hjk : j = k; · subst j; exact le_sup_right
          · exact le_trans (le_iSup₂_of_le j (by omega : j ≤ k - 1) le_rfl) le_sup_left)
          (sup_le (sl2WeightFiltration_monotone Y w (by omega))
            (weightEigenspace_le_sl2Weight Y w k))
      obtain ⟨y, hy, z, hz, hxyz⟩ := Submodule.mem_sup.mp
        (by rw [← hsup]; exact x.2 : x.1 ∈ sl2WeightFiltration Y w (k - 1) ⊔ weightEigenspace Y w k)
      refine ⟨⟨z, hz⟩, (Submodule.Quotient.eq _).mpr ?_⟩
      change z - x.1 ∈ sl2WeightFiltration Y w (k - 1)
      rw [show z - x.1 = -y by rw [← hxyz]; abel]; exact Submodule.neg_mem _ hy⟩

/-- Action of `sl2GradedEquiv` on an eigenvector `x ∈ V_k`. -/
theorem sl2GradedEquiv_apply (Y : Module.End K V) (w k : ℤ) (x : weightEigenspace Y w k) :
    sl2GradedEquiv Y w k x =
      Submodule.Quotient.mk ⟨x.1, weightEigenspace_le_sl2Weight Y w k x.2⟩ := by rfl

private theorem sl2_descend_of_Nplus_eq_zero {t : EndTriple K V} (ht : IsSl2Triple t) {w : ℤ}
    {r m : ℕ} {v : V} (hv : v ∈ weightEigenspace t.Y w (w + (r : ℤ))) (hNp0 : t.Nplus v = 0)
    (hmr : m ≠ r) (hNm1 : (t.N ^ (m + 1)) v = 0) : (t.N ^ m) v = 0 := by
  have hYv : t.Y v = (r : K) • v := by
    have h := mem_weightEigenspace_iff.mp hv; rw [add_sub_cancel_left] at h; exact_mod_cast h
  have hcm := DFunLike.congr_fun (ht.lie_Nplus_pow_N m) v
  change t.Nplus ((t.N ^ (m + 1)) v) - (t.N ^ (m + 1)) (t.Nplus v) =
    ((m + 1 : ℕ) : ℤ) • (t.N ^ m) (t.Y v - (m : ℤ) • v) at hcm
  rw [hNm1, hNp0, map_zero, map_zero, sub_self, hYv, ← Int.cast_smul_eq_zsmul K (m : ℤ) v,
    ← sub_smul, map_smul, ← Int.cast_smul_eq_zsmul K, smul_smul] at hcm
  exact (smul_eq_zero.mp hcm.symm).resolve_left <|
    mul_ne_zero (by norm_cast) (sub_ne_zero.mpr (by exact_mod_cast hmr.symm))
variable [FiniteDimensional K V]
private theorem exists_weight_bounds (Y : Module.End K V) (w : ℤ) :
    ∃ a b : ℤ, ∀ k : ℤ, k ≤ a ∨ b < k → weightEigenspace Y w k = ⊥ := by
  have hfin : {k : ℤ | weightEigenspace Y w k ≠ ⊥}.Finite := by
    by_contra hinf
    obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank K V + 1)
    have hne : ∀ i : s, ∃ v : V, v ∈ weightEigenspace Y w i.1 ∧ v ≠ 0 := fun i ↦ by
      by_contra h; exact hs_sub i.2 (eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot K).mpr <| by
        by_contra hv0; exact h ⟨v, hv, hv0⟩)
    choose v hv_mem hv_ne using hne
    have hle := (((iSupIndep_weightEigenspace Y w).comp Subtype.val_injective).linearIndependent
      (fun i : s ↦ weightEigenspace Y w i.1) hv_mem hv_ne).fintype_card_le_finrank
    rw [Fintype.card_coe, hs_card] at hle; omega
  let S : Finset ℤ := hfin.toFinset
  refine ⟨if h : S.Nonempty then S.min' h - 1 else 0,
    if h : S.Nonempty then S.max' h else 0, fun k hk ↦ ?_⟩
  by_contra hne; have hmem : k ∈ S := hfin.mem_toFinset.mpr hne; have hS : S.Nonempty := ⟨k, hmem⟩
  have hmin := S.min'_le k hmem; have hmax := S.le_max' k hmem
  rcases hk with h1 | h2 <;> simp only [hS, ↓reduceDIte] at * <;> omega

/-- On a finite-dimensional weight-split space, `t.N` is automatically nilpotent. -/
theorem IsSl2Triple.isNilpotent_N {t : EndTriple K V} (ht : IsSl2Triple t) {w : ℤ}
    (hsplit : IsWeightSplit t.Y w) : IsNilpotent t.N := by
  obtain ⟨a, b, hvan⟩ := exists_weight_bounds t.Y w; refine ⟨(b - a).toNat + 1, ?_⟩
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← hsplit]; refine iSup_le fun k x hx ↦ ?_
  by_cases hkb : b < k
  · rw [hvan k (Or.inr hkb)] at hx
    exact LinearMap.mem_ker.mpr (by rw [(Submodule.mem_bot K).mp hx, map_zero])
  · have hmem := pow_N_mem_weightEigenspace ht w ((b - a).toNat + 1) k hx
    rw [hvan _ (Or.inl (by omega))] at hmem
    exact LinearMap.mem_ker.mpr ((Submodule.mem_bot K).mp hmem)

private theorem sl2_N_pow_injective_on_weight {t : EndTriple K V} (ht : IsSl2Triple t) {w : ℤ}
    (hsplit : IsWeightSplit t.Y w) :
    ∀ (r : ℕ) {v : V}, v ∈ weightEigenspace t.Y w (w + (r : ℤ)) → (t.N ^ r) v = 0 → v = 0 := by
  obtain ⟨s₀, hs₀⟩ := ht.dual.isNilpotent_N (isWeightSplit_dual hsplit)
  have hs₀' : t.Nplus ^ s₀ = 0 := hs₀
  have hmain : ∀ (s r : ℕ) (v : V), v ∈ weightEigenspace t.Y w (w + (r : ℤ)) →
      (t.N ^ r) v = 0 → (t.Nplus ^ s) v = 0 → v = 0 := fun s ↦ by
    induction s with
    | zero => intro _ _ _ _ h0; simpa using h0
    | succ s ih =>
      intro r v hv hNr hNs
      have hNp0 : t.Nplus v = 0 := ih (r + 2) (t.Nplus v)
        (by simpa only [show w + (r : ℤ) + 2 = w + ((r + 2 : ℕ) : ℤ) by push_cast; ring] using
          ht.Nplus_mem_weightEigenspace hv)
        (sl2_pow_Nplus_eq_zero_of_pow_N ht hv (by rw [pow_succ_l, hNr, map_zero]))
        (by rwa [← pow_succ_r])
      have hdesc : ∀ m : ℕ, m ≤ r → (t.N ^ m) v = 0 → v = 0 := fun m ↦ by
        induction m with
        | zero => intro _ h0; simpa using h0
        | succ m ihm =>
          intro hmr hNm1
          exact ihm (by omega) (sl2_descend_of_Nplus_eq_zero ht hv hNp0 (by omega) hNm1)
      exact hdesc r le_rfl hNr
  exact fun r {v} hv hNr ↦ hmain s₀ r v hv hNr (by rw [hs₀']; rfl)

/-- **The `sl₂` Weight-Splitting Theorem**: `sl2WeightFiltration t.Y w = W(t.N, w)`. -/
theorem sl2WeightFiltration_eq_monodromyWeightFiltration {t : EndTriple K V} (ht : IsSl2Triple t)
    {w : ℤ} (hsplit : IsWeightSplit t.Y w) (hN : IsNilpotent t.N := ht.isNilpotent_N hsplit) :
    sl2WeightFiltration t.Y w = monodromyWeightFiltration t.N hN w := by
  obtain ⟨a, b, hvan⟩ := exists_weight_bounds t.Y w
  let Vw := weightEigenspace t.Y w; let Wy := sl2WeightFiltration t.Y w
  have hmap : ∀ k : ℤ, ∀ x ∈ Wy k, t.N x ∈ Wy (k - 2) := fun k x hx ↦
    (iSup₂_le fun j hj y hy ↦ (le_iSup_of_le (j - 2) (le_iSup_of_le (by omega) le_rfl) :
      Vw (j - 2) ≤ Wy (k - 2)) (ht.N_mem_weightEigenspace hy) : Wy k ≤ (Wy (k - 2)).comap t.N) hx
  have his : IsMonodromyWeightFiltration t.N w Wy := by
    refine ⟨sl2WeightFiltration_monotone t.Y w, ⟨b, eq_top_iff.mpr (hsplit ▸ iSup_le fun k ↦ by
      by_cases hkb : k ≤ b; · exact le_iSup_of_le k (le_iSup_of_le hkb le_rfl)
      · rw [hvan k (Or.inr (by omega))]; exact bot_le)⟩,
      ⟨a, eq_bot_iff.mpr (iSup₂_le fun k hk ↦ by rw [hvan k (Or.inl hk)])⟩, hmap, fun r ↦ ?_⟩
    let f : Vw (w + (r : ℤ)) →ₗ[K] Vw (w - (r : ℤ)) :=
      ((t.N ^ r).domRestrict _).codRestrict _ fun x ↦ by
        have h := pow_N_mem_weightEigenspace ht w r (w + (r : ℤ)) x.2
        rwa [show w + (r : ℤ) - 2 * (r : ℤ) = w - (r : ℤ) by ring] at h
    have hf_inj : Function.Injective f := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr
      fun x hx ↦ (Submodule.mem_bot K).mpr <| Subtype.ext <| sl2_N_pow_injective_on_weight ht hsplit
        r x.2 (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
    have hdual_mem : ∀ x : Vw (w - (r : ℤ)), x.1 ∈ weightEigenspace t.dual.Y (-w) (-w + (r : ℤ)) :=
      fun x ↦ by
        rw [show -w + (r : ℤ) = -(w - (r : ℤ)) by ring]; exact mem_weightEigenspace_dual.mpr x.2
    let g : Vw (w - (r : ℤ)) →ₗ[K] Vw (w + (r : ℤ)) :=
      ((t.Nplus ^ r).domRestrict _).codRestrict _ fun x ↦ by
        have h := pow_N_mem_weightEigenspace ht.dual (-w) r (-w + (r : ℤ)) (hdual_mem x)
        rw [show -w + (r : ℤ) - 2 * (r : ℤ) = -(w + (r : ℤ)) by ring] at h
        exact mem_weightEigenspace_dual.mp h
    have hg_inj : Function.Injective g := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr
      fun x hx ↦ (Submodule.mem_bot K).mpr <| Subtype.ext <| sl2_N_pow_injective_on_weight ht.dual
        (isWeightSplit_dual hsplit) r (hdual_mem x)
        (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
    have hf_bij : Function.Bijective f := ⟨hf_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
        (LinearMap.finrank_le_finrank_of_injective hf_inj)
        (LinearMap.finrank_le_finrank_of_injective hg_inj))).mp hf_inj⟩
    have hcomm : ⇑(monodromyGradedMap Wy t.N hmap w r) = ⇑((sl2GradedEquiv t.Y w
        (w - (r : ℤ))).toLinearMap ∘ₗ f ∘ₗ
        (sl2GradedEquiv t.Y w (w + (r : ℤ))).symm.toLinearMap) := by
      funext q; obtain ⟨x, rfl⟩ := (sl2GradedEquiv t.Y w (w + (r : ℤ))).surjective q
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        sl2GradedEquiv_apply, sl2GradedEquiv_apply, monodromyGradedMap_mk]; rfl
    rw [hcomm]; exact (sl2GradedEquiv t.Y w (w - (r : ℤ))).bijective.comp
      (hf_bij.comp (sl2GradedEquiv t.Y w (w + (r : ℤ))).symm.bijective)
  exact his.eq_monodromyWeightFiltration hN

/-- **Primitive = Highest Weight**: `v ∈ V_{w + r}` represents a class in `P_{w + r}` iff
`N⁺ v = 0`. -/
theorem sl2GradedEquiv_primitive_iff {t : EndTriple K V} (ht : IsSl2Triple t) {w : ℤ}
    (hsplit : IsWeightSplit t.Y w) (hN : IsNilpotent t.N := ht.isNilpotent_N hsplit) (r : ℕ)
    (v : weightEigenspace t.Y w (w + (r : ℤ))) :
    (Submodule.Quotient.mk ⟨v.1, (sl2WeightFiltration_eq_monodromyWeightFiltration ht hsplit hN) ▸
      weightEigenspace_le_sl2Weight t.Y w (w + (r : ℤ)) v.2⟩ :
        filtrationGraded (monodromyWeightFiltration t.N hN w) (w + (r : ℤ))) ∈
      monodromyPrimitiveSubmodule t.N hN w r ↔ t.Nplus v.1 = 0 := by
  have hWeq := sl2WeightFiltration_eq_monodromyWeightFiltration ht hsplit hN
  have hdisj : Disjoint (weightEigenspace t.Y w (w - (r : ℤ) - 2))
      (sl2WeightFiltration t.Y w (w - (r : ℤ) - 2 - 1)) :=
    (iSupIndep_def.mp (iSupIndep_weightEigenspace t.Y w) _).mono_right
      (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (by omega) le_rfl)
  rw [monodromyPrimitiveSubmodule, LinearMap.mem_ker, monodromyPrimitiveMap_mk,
    Submodule.Quotient.mk_eq_zero]
  have hprim_iff : ((t.N ^ (r + 1)) v.1 ∈
      monodromyWeightFiltration t.N hN w (w - (r : ℤ) - 2 - 1)) ↔ (t.N ^ (r + 1)) v.1 = 0 := by
    rw [← hWeq]; refine ⟨fun hmem ↦ ?_, fun h0 ↦ h0.symm ▸ Submodule.zero_mem _⟩
    have hv_eig : (t.N ^ (r + 1)) v.1 ∈ weightEigenspace t.Y w (w - (r : ℤ) - 2) := by
      have h := pow_N_mem_weightEigenspace ht w (r + 1) (w + (r : ℤ)) v.2
      rwa [show w + (r : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) = w - (r : ℤ) - 2 by push_cast; ring] at h
    exact (Submodule.mem_bot K).mp (hdisj.le_bot ⟨hv_eig, hmem⟩)
  change (t.N ^ (r + 1)) v.1 ∈ monodromyWeightFiltration t.N hN w (w - (r : ℤ) - 2 - 1) ↔ _
  rw [hprim_iff]; constructor
  · intro hNr1
    exact sl2_N_pow_injective_on_weight ht hsplit (r + 2) (by
      simpa only [show w + (r : ℤ) + 2 = w + ((r + 2 : ℕ) : ℤ) by push_cast; ring] using
        ht.Nplus_mem_weightEigenspace v.2) (sl2_pow_Nplus_eq_zero_of_pow_N ht v.2 hNr1)
  · intro hNp0; obtain ⟨d, hd⟩ := hN
    have hdesc : ∀ k : ℕ, (t.N ^ (r + 1 + k)) v.1 = 0 → (t.N ^ (r + 1)) v.1 = 0 := fun k ↦ by
      induction k with
      | zero => exact id
      | succ k ih => intro hk1; exact ih (sl2_descend_of_Nplus_eq_zero ht v.2 hNp0 (by omega)
          (by rwa [show r + 1 + k + 1 = r + 1 + (k + 1) by omega]))
    exact hdesc d (by rw [pow_zero_le hd (by omega : d ≤ r + 1 + d)]; rfl)
end Sl2SplittingField
end Sl2Triples
/-! ### 5. Ground Realizations and Sharpness Counterexamples -/
section GroundRealizations
/-- Explicit `sl₂`-triple `(N, Y, N⁺)` for the rank-`2` degenerating elliptic curve on `ℚ^2`. -/
@[expose] def jordan2Triple : EndTriple ℚ (Fin 2 → ℚ) :=
  ⟨⟨⟨fun x ↦ ![x 1, 0], fun _ _ ↦ by ext i; fin_cases i <;> simp⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> simp⟩,
   ⟨⟨fun x ↦ ![-x 0, x 1], fun _ _ ↦ by ext i; fin_cases i <;> simp; ring⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> simp⟩,
   ⟨⟨fun x ↦ ![0, x 0], fun _ _ ↦ by ext i; fin_cases i <;> simp⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> simp⟩⟩

/-- Standard symplectic polarization form `Q(x, y) = x₁ y₀ - x₀ y₁` on `ℚ^2`. -/
@[expose] def jordan2SymplecticForm : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y : Fin 2 → ℚ ↦ x 1 * y 0 - x 0 * y 1) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- `jordan2Triple.N ^ 2 = 0`. -/
theorem jordan2N_sq : jordan2Triple.N ^ 2 = 0 := by
  ext x i; fin_cases i <;> simp [jordan2Triple, sq]

/-- Ground realization 1: exact monodromy filtration `W_{-1} = ⊥ ⊂ W_0 = im N ⊂ W_2 = ⊤`,
`sl₂` weight splitting, and symplectic polarization compatibility for `jordan2Triple` at `w = 1`. -/
theorem jordan2_monodromy_and_polarization :
    let hN : IsNilpotent jordan2Triple.N := ⟨2, jordan2N_sq⟩
    IsSl2Triple jordan2Triple ∧ IsWeightSplit jordan2Triple.Y 1 ∧
    monodromyWeightFiltration jordan2Triple.N hN 1 (-1) = ⊥ ∧
    monodromyWeightFiltration jordan2Triple.N hN 1 0 = LinearMap.range jordan2Triple.N ∧
    monodromyWeightFiltration jordan2Triple.N hN 1 1 = LinearMap.ker jordan2Triple.N ∧
    monodromyWeightFiltration jordan2Triple.N hN 1 2 = ⊤ ∧
    sl2WeightFiltration jordan2Triple.Y 1 = monodromyWeightFiltration jordan2Triple.N hN 1 ∧
    IsWeightSymmetric jordan2SymplecticForm 1 ∧ jordan2SymplecticForm.Nondegenerate ∧
    IsSkewAdjoint jordan2SymplecticForm jordan2Triple.N ∧
    IsSkewAdjoint jordan2SymplecticForm jordan2Triple.Y ∧
    jordan2SymplecticForm ![0, 1] (jordan2Triple.N ![0, 1]) = 1 := by
  intro hN
  have htriple : IsSl2Triple jordan2Triple := ⟨by
    ext x i; fin_cases i
    · simp [jordan2Triple, Ring.lie_def]; ring
    · simp [jordan2Triple, Ring.lie_def], by
    ext x i; fin_cases i
    · simp [jordan2Triple, Ring.lie_def]
    · simp [jordan2Triple, Ring.lie_def]; ring, by
    ext x i; fin_cases i <;> simp [jordan2Triple, Ring.lie_def]⟩
  have hsplit : IsWeightSplit jordan2Triple.Y 1 := by
    rw [IsWeightSplit, eq_top_iff]; intro x _
    rw [show x = ![x 0, 0] + ![0, x 1] by ext i; fin_cases i <;> simp]
    exact Submodule.add_mem _ (le_iSup (weightEigenspace jordan2Triple.Y 1) (0 : ℤ)
      (mem_weightEigenspace_iff.mpr <| by ext i; fin_cases i <;> simp [jordan2Triple]))
      (le_iSup (weightEigenspace jordan2Triple.Y 1) (2 : ℤ)
        (mem_weightEigenspace_iff.mpr <| by ext i; fin_cases i <;> simp [jordan2Triple]))
  have hsym : IsWeightSymmetric jordan2SymplecticForm 1 := fun x y ↦ by
    simp only [jordan2SymplecticForm, LinearMap.mk₂_apply, Int.not_even_one, ↓reduceIte]; ring
  have hW := monodromyWeightFiltration_of_sq_eq_zero hN jordan2N_sq 1
  refine ⟨htriple, hsplit, by rw [hW]; norm_num, by rw [hW]; norm_num, by rw [hW]; norm_num,
    by rw [hW]; norm_num, sl2WeightFiltration_eq_monodromyWeightFiltration htriple hsplit hN, hsym,
    nondegenerate_of_separatingLeft hsym fun x hx ↦ ?_,
    fun _ _ ↦ by simp [jordan2SymplecticForm, jordan2Triple],
    fun _ _ ↦ by simp [jordan2SymplecticForm, jordan2Triple],
    by simp [jordan2SymplecticForm, jordan2Triple]⟩
  have h0 : x 1 = 0 := by simpa [jordan2SymplecticForm] using hx ![1, 0]
  have h1 : x 0 = 0 := by simpa [jordan2SymplecticForm] using hx ![0, 1]
  ext i; fin_cases i <;> first | exact h1 | exact h0

/-- Explicit `sl₂`-triple `(N, Y, N⁺)` for the rank-`3` Type III K3 degeneration on `ℚ^3`. -/
@[expose] def jordan3Triple : EndTriple ℚ (Fin 3 → ℚ) :=
  ⟨⟨⟨fun x ↦ ![x 1, x 2, 0], fun _ _ ↦ by ext i; fin_cases i <;> simp⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> simp⟩,
   ⟨⟨fun x ↦ ![-2 * x 0, 0, 2 * x 2], fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩,
   ⟨⟨fun x ↦ ![0, 2 * x 0, 2 * x 1], fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩,
      fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring⟩⟩

/-- Symmetric polarization form `Q(x, y) = x₀ y₂ - x₁ y₁ + x₂ y₀` on `ℚ^3` (weight `2`). -/
@[expose] def jordan3SymmetricForm : LinearMap.BilinForm ℚ (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y : Fin 3 → ℚ ↦ x 0 * y 2 - x 1 * y 1 + x 2 * y 0)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- `jordan3Triple.N ^ 3 = 0`. -/
theorem jordan3N_cube : jordan3Triple.N ^ 3 = 0 := by
  ext x i; fin_cases i <;> simp [jordan3Triple, pow_succ]

/-- Ground realization 2: `jordan3Triple` is a weight-split `sl₂`-triple at `w = 2` compatible with
`jordan3SymmetricForm`, with exact monodromy filtration and top pairing `Q(e₂, N²e₂) = 1`. -/
theorem jordan3_monodromy_and_polarization :
    let hN : IsNilpotent jordan3Triple.N := ⟨3, jordan3N_cube⟩
    IsSl2Triple jordan3Triple ∧ IsWeightSplit jordan3Triple.Y 2 ∧
    monodromyWeightFiltration jordan3Triple.N hN 2 (-1) = ⊥ ∧
    monodromyWeightFiltration jordan3Triple.N hN 2 0 = LinearMap.range (jordan3Triple.N ^ 2) ∧
    monodromyWeightFiltration jordan3Triple.N hN 2 3 = LinearMap.ker (jordan3Triple.N ^ 2) ∧
    monodromyWeightFiltration jordan3Triple.N hN 2 4 = ⊤ ∧
    sl2WeightFiltration jordan3Triple.Y 2 = monodromyWeightFiltration jordan3Triple.N hN 2 ∧
    IsWeightSymmetric jordan3SymmetricForm 2 ∧ jordan3SymmetricForm.Nondegenerate ∧
    IsSkewAdjoint jordan3SymmetricForm jordan3Triple.N ∧
    jordan3SymmetricForm ![0, 0, 1] ((jordan3Triple.N ^ 2) ![0, 0, 1]) = 1 := by
  intro hN
  have htriple : IsSl2Triple jordan3Triple := ⟨by
    ext x i; fin_cases i <;> simp [jordan3Triple, Ring.lie_def], by
    ext x i; fin_cases i <;> simp [jordan3Triple, Ring.lie_def], by
    ext x i; fin_cases i <;> simp [jordan3Triple, Ring.lie_def]⟩
  have hsplit : IsWeightSplit jordan3Triple.Y 2 := by
    rw [IsWeightSplit, eq_top_iff]; intro x _
    rw [show x = ![x 0, 0, 0] + ![0, x 1, 0] + ![0, 0, x 2] by ext i; fin_cases i <;> simp]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (le_iSup (weightEigenspace jordan3Triple.Y 2) (0 : ℤ)
        (mem_weightEigenspace_iff.mpr <| by ext i; fin_cases i <;> simp [jordan3Triple]))
      (le_iSup (weightEigenspace jordan3Triple.Y 2) (2 : ℤ)
        (mem_weightEigenspace_iff.mpr <| by ext i; fin_cases i <;> simp [jordan3Triple])))
      (le_iSup (weightEigenspace jordan3Triple.Y 2) (4 : ℤ)
        (mem_weightEigenspace_iff.mpr <| by ext i; fin_cases i <;> simp [jordan3Triple]))
  have hsym : IsWeightSymmetric jordan3SymmetricForm 2 := fun x y ↦ by
    simp only [jordan3SymmetricForm, LinearMap.mk₂_apply, show Even (2 : ℤ) from ⟨1, rfl⟩,
      ↓reduceIte]; ring
  have hW := monodromyWeightFiltration_of_cube_eq_zero hN jordan3N_cube 2
  refine ⟨htriple, hsplit, by rw [hW]; norm_num, by rw [hW]; norm_num, by rw [hW]; norm_num,
    by rw [hW]; norm_num, sl2WeightFiltration_eq_monodromyWeightFiltration htriple hsplit hN, hsym,
    nondegenerate_of_separatingLeft hsym fun x hx ↦ ?_,
    fun _ _ ↦ by simp [jordan3SymmetricForm, jordan3Triple],
    by simp [jordan3SymmetricForm, jordan3Triple, sq]⟩
  have h0 : x 2 = 0 := by simpa [jordan3SymmetricForm] using hx ![1, 0, 0]
  have h1 : x 1 = 0 := by simpa [jordan3SymmetricForm] using hx ![0, 1, 0]
  have h2 : x 0 = 0 := by simpa [jordan3SymmetricForm] using hx ![0, 0, 1]
  ext i; fin_cases i <;> first | exact h2 | exact h1 | exact h0

/-- Sharpness 1 (nilpotency necessity): `id` on `ℚ^2` admits no monodromy weight filtration. -/
theorem not_exists_monodromyWeightFiltration_id (w : ℤ) :
    ¬ ∃ W : ℤ → Submodule ℚ (Fin 2 → ℚ),
      IsMonodromyWeightFiltration (LinearMap.id : Module.End ℚ (Fin 2 → ℚ)) w W := by
  rintro ⟨W, hW⟩; obtain ⟨d, hd⟩ := hW.isNilpotent
  have h1 : ((1 : Module.End ℚ (Fin 2 → ℚ)) ^ d) ![1, 0] 0 = 0 := by
    rw [show (1 : Module.End ℚ (Fin 2 → ℚ)) = LinearMap.id from rfl, hd]; rfl
  simp at h1

/-- Sharpness 2 (skew-adjointness necessity): the symmetric nondegenerate dot-product form on `ℚ^2`
(weight `0`) fails `IsSkewAdjoint` and fails `W_{-1} ⊥ W_0` for `jordan2Triple.N` at `w = 0`. -/
theorem not_orthogonal_monodromy_of_dotProduct :
    let hN : IsNilpotent jordan2Triple.N := ⟨2, jordan2N_sq⟩
    let B : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
      LinearMap.mk₂ ℚ (fun x y : Fin 2 → ℚ ↦ x 0 * y 0 + x 1 * y 1) (fun _ _ _ ↦ by simp; ring)
        (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    IsWeightSymmetric B 0 ∧ B.Nondegenerate ∧ ¬ IsSkewAdjoint B jordan2Triple.N ∧
      ¬ (∀ x ∈ monodromyWeightFiltration jordan2Triple.N hN 0 (-1),
          ∀ y ∈ monodromyWeightFiltration jordan2Triple.N hN 0 0, B x y = 0) := by
  intro hN B
  have hsym : IsWeightSymmetric B 0 := fun x y ↦ by
    simp only [B, LinearMap.mk₂_apply, show Even (0 : ℤ) from ⟨0, rfl⟩, ↓reduceIte]; ring
  refine ⟨hsym, nondegenerate_of_separatingLeft hsym fun x hx ↦ ?_, fun hsk ↦ ?_, fun horth ↦ ?_⟩
  · have h0 : x 0 = 0 := by simpa [B] using hx ![1, 0]
    have h1 : x 1 = 0 := by simpa [B] using hx ![0, 1]
    ext i; fin_cases i <;> first | exact h0 | exact h1
  · have h1 := hsk ![0, 1] ![1, 0]; simp [B, jordan2Triple] at h1
  · have he0 : ![1, 0] ∈ monodromyWeightFiltration jordan2Triple.N hN 0 (-1) := by
      rw [monodromyWeightFiltration_of_sq_eq_zero hN jordan2N_sq]
      simp only [show (-1 : ℤ) = 0 - 1 by omega, ↓reduceIte]
      exact ⟨![0, 1], by ext i; fin_cases i <;> simp [jordan2Triple]⟩
    have h0 := horth ![1, 0] he0 ![1, 0]
      (monodromyWeightFiltration_monotone jordan2Triple.N hN 0 (by omega : (-1 : ℤ) ≤ 0) he0)
    simp [B] at h0

/-- Sharpness 3 (center uniqueness): the center-`0` monodromy filtration of `jordan2Triple.N` fails
to be a monodromy weight filtration at center `1`. -/
theorem not_isMonodromyWeightFiltration_jordan2_shifted :
    ¬ IsMonodromyWeightFiltration jordan2Triple.N 1
        (monodromyWeightFiltration jordan2Triple.N ⟨2, jordan2N_sq⟩ 0) := by
  intro hbad; have heq := congrFun (hbad.eq_monodromyWeightFiltration ⟨2, jordan2N_sq⟩) 1
  rw [monodromyWeightFiltration_of_sq_eq_zero ⟨2, jordan2N_sq⟩ jordan2N_sq 0 1,
    monodromyWeightFiltration_of_sq_eq_zero ⟨2, jordan2N_sq⟩ jordan2N_sq 1 1] at heq
  norm_num at heq
  have hmem : (![0, 1] : Fin 2 → ℚ) ∈ LinearMap.ker jordan2Triple.N := heq ▸ Submodule.mem_top
  have h0 := congrFun (LinearMap.mem_ker.mp hmem) 0; simp [jordan2Triple] at h0
end GroundRealizations
end PaperLib.AlgebraicGeometry.HodgeStructure
