/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.CongruenceRelation.SeedCompatibleSystem

/-!
# Deligne Monodromy-Weight Filtration, Hard Lefschetz, and Monodromy-Weight Purity

Canonical textbook Deligne monodromy filtration (`M_•`), Hard Lefschetz isomorphisms
`N^k : Gr_k^M ≃ Gr_{-k}^M`, uniqueness (Deligne, Weil II, Prop. 1.6.1), characteristic-polynomial
factorization along `M_•`, and monodromy-weight purity functoriality, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions & results

* `monodromyFil`, `monodromyGr`, `monodromyGrShiftMap`, `hardLefschetzEquiv`, `monodromyFil_unique`:
  canonical increasing monodromy filtration `M_k(N) = ⨆ (p - q ≤ k), ker (N^(p+1)) ⊓ range (N^q)`,
  Hard Lefschetz isomorphisms `N^k : Gr_k^M ≃ₗ[K] Gr_{-k}^M`, and Deligne's uniqueness theorem.
* `grFrobEnd`, `hardLefschetzEquiv_intertwine_grFrobEnd`, `charpoly_eq_mul_restrict_mapQ`,
  `charpoly_eq_prod_grFrobEnd`: induced graded Frobenius endomorphisms and charpoly factorization.
* `IsMonodromyWeightPure`, `isMonodromyWeightPure_iff_of_monodromy_zero`,
  `hardLefschetz_grFrobEnd_isPureOfWeight`, `monodromy_eq_zero_of_isPureOfWeight_and_intertwine`,
  `frobWeight_bounds_of_isMonodromyWeightPure`, `isMonodromyWeightPure_smul_qpow`,
  `isMonodromyWeightPure_conj`, `isMonodromyWeightPure_pow`: monodromy-weight purity and stability.

## References

* P. Deligne, *La conjecture de Weil : II*, Publ. Math. IHÉS **52** (1980), 137--252, §1.6.
* P. Deligne, *Les constantes des équations fonctionnelles des fonctions $L$*, LNM **349** (1973).
* M. Harris and R. Taylor, *Simple Shimura Varieties*, Princeton, 2001, doi:10.1515/9781400837205.
* R. Taylor and T. Yoshida, *J. Amer. Math. Soc.* **20** (2007), 467--493.
* S. W. Shin, *Ann. of Math.* **173** (2011), 1645--1741, doi:10.4007/annals.2011.173.3.9.
* A. Caraiani, *Duke Math. J.* **161** (2012), 2311--2413, doi:10.1215/00127094-1723706.
-/

open scoped Matrix BigOperators

public section

noncomputable section

namespace PaperLib.MonodromyWeightFiltration

open Submodule Finset
open scoped Matrix _root_.Polynomial
open PaperLib.SeedCompatibleSystem

/-! ### Section 1: Deligne's Canonical Monodromy Filtration, Hard Lefschetz & Uniqueness -/

section DeligneFiltration

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Deligne's canonical increasing monodromy filtration attached to an endomorphism `N : End K V`:
`M_k(N) = ⨆ (p - q ≤ k), ker (N ^ (p + 1)) ⊓ range (N ^ q)`. -/
@[expose]
def monodromyFil (N : Module.End K V) (k : ℤ) : Submodule K V :=
  ⨆ (p : ℕ) (q : ℕ) (_ : (p : ℤ) - (q : ℤ) ≤ k),
    LinearMap.ker (N ^ (p + 1)) ⊓ LinearMap.range (N ^ q)

/-- The `k`-th graded piece `Gr_k^M = M_k(N) / M_{k-1}(N)` of the monodromy filtration. -/
abbrev monodromyGr (N : Module.End K V) (k : ℤ) : Type _ :=
  monodromyFil N k ⧸ (monodromyFil N (k - 1)).comap (monodromyFil N k).subtype

lemma ker_inf_range_le_monodromyFil (N : Module.End K V) {p q : ℕ} {k : ℤ}
    (h : (p : ℤ) - (q : ℤ) ≤ k) :
    LinearMap.ker (N ^ (p + 1)) ⊓ LinearMap.range (N ^ q) ≤ monodromyFil N k :=
  le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le h le_rfl))

private lemma pow_intertwine_smul {Φ N : Module.End K V} {c : K}
    (hinter : Φ ∘ₗ N = c • (N ∘ₗ Φ)) (m : ℕ) :
    Φ ∘ₗ (N ^ m) = c ^ m • ((N ^ m) ∘ₗ Φ) := by
  induction m with
  | zero => simp; rfl
  | succ m ih =>
    calc Φ ∘ₗ (N ^ (m + 1)) = (Φ ∘ₗ (N ^ m)) ∘ₗ N := by rw [pow_succ]; rfl
      _ = c ^ m • ((N ^ m) ∘ₗ (Φ ∘ₗ N)) := by rw [ih]; ext v; simp
      _ = c ^ (m + 1) • ((N ^ (m + 1)) ∘ₗ Φ) := by
        rw [hinter]; ext v; simp [pow_succ, smul_smul]

private lemma pow_comm_end (N : Module.End K V) (a b : ℕ) : N ^ a * N ^ b = N ^ b * N ^ a := by
  rw [← pow_add, ← pow_add, add_comm]

theorem monodromyFil_mono (N : Module.End K V) {k₁ k₂ : ℤ} (h : k₁ ≤ k₂) :
    monodromyFil N k₁ ≤ monodromyFil N k₂ :=
  iSup₂_mono fun _ _ ↦ iSup_mono' fun h1 ↦ ⟨h1.trans h, le_rfl⟩

theorem monodromyFil_zero (k : ℤ) :
    monodromyFil (0 : Module.End K V) k = if 0 ≤ k then ⊤ else ⊥ := by
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte, eq_top_iff]
    have hle := ker_inf_range_le_monodromyFil (0 : Module.End K V) (p := 0) (q := 0) (k := k)
      (by simpa using hk)
    refine le_trans (le_inf ?_ ?_) hle
    · intro v _; simp
    · intro v _; exact ⟨v, by simp⟩
  · simp only [hk, ↓reduceIte, eq_bot_iff]
    refine iSup₂_le fun p q ↦ iSup_le fun hpq ↦ ?_
    rw [zero_pow (by omega : q ≠ 0), LinearMap.range_zero, inf_bot_eq]

theorem monodromyFil_eq_top {N : Module.End K V} {d : ℕ} (hN : N ^ d = 0) {k : ℤ}
    (hk : (d : ℤ) - 1 ≤ k) : monodromyFil N k = ⊤ := by
  rw [eq_top_iff]
  cases d with
  | zero =>
    intro v _
    have hv : v = 0 := by simpa using LinearMap.congr_fun hN v
    rw [hv]; exact zero_mem _
  | succ r =>
    have hle := ker_inf_range_le_monodromyFil N (p := r) (q := 0) (k := k)
      (by push_cast at hk ⊢; omega)
    refine le_trans (le_inf ?_ ?_) hle
    · intro v _; rw [LinearMap.mem_ker, hN, LinearMap.zero_apply]
    · intro v _; exact ⟨v, by simp⟩

theorem monodromyFil_eq_bot {N : Module.End K V} {d : ℕ} (hN : N ^ d = 0) {k : ℤ}
    (hk : k ≤ -(d : ℤ)) : monodromyFil N k = ⊥ := by
  rw [eq_bot_iff]
  refine iSup₂_le fun p q ↦ iSup_le fun hpq ↦ ?_
  have h0 : N ^ q = 0 := by rw [← Nat.add_sub_of_le (by omega : d ≤ q), pow_add, hN, zero_mul]
  rw [h0, LinearMap.range_zero, inf_bot_eq]

private lemma map_monodromyFil_le_of_step {W : Type*} [AddCommGroup W] [Module K W]
    {N : Module.End K V} (f : V →ₗ[K] W) (k : ℤ) (T : Submodule K W)
    (hstep : ∀ p q : ℕ, (p : ℤ) - (q : ℤ) ≤ k → ∀ u : V,
      (N ^ (p + 1)) ((N ^ q) u) = 0 → f ((N ^ q) u) ∈ T) :
    (monodromyFil N k).map f ≤ T := by
  rw [monodromyFil, Submodule.map_iSup]
  refine iSup_le fun p ↦ ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun q ↦ ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hpq ↦ ?_
  rintro _ ⟨v, ⟨hv_ker, u, rfl⟩, rfl⟩
  exact hstep p q hpq u hv_ker

/-- `N` shifts `monodromyFil N` down by `2`: `(M_k(N)).map N ≤ M_{k-2}(N)`. -/
theorem map_monodromyFil_le (N : Module.End K V) (k : ℤ) :
    (monodromyFil N k).map N ≤ monodromyFil N (k - 2) :=
  map_monodromyFil_le_of_step N k _ fun p q hpq u hv_ker ↦ by
    cases p with
    | zero =>
      rw [pow_one] at hv_ker
      rw [hv_ker]; exact zero_mem _
    | succ p' =>
      refine ker_inf_range_le_monodromyFil N (p := p') (q := q + 1)
        (by push_cast at hpq ⊢; omega) ?_
      refine ⟨?_, u, by rw [pow_succ', mul_apply_eq_comp]⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simpa [pow_succ, mul_apply_eq_comp] using hv_ker

/-- `N ^ m` shifts `monodromyFil N` down by `2 * m`. -/
theorem map_pow_monodromyFil_le (N : Module.End K V) (m : ℕ) (k : ℤ) :
    (monodromyFil N k).map (N ^ m) ≤ monodromyFil N (k - 2 * (m : ℤ)) := by
  induction m generalizing k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, mul_zero, sub_zero]
    rintro _ ⟨v, hv, rfl⟩; exact hv
  | succ m ih =>
    calc (monodromyFil N k).map (N ^ (m + 1))
        = ((monodromyFil N k).map (N ^ m)).map N := by
          rw [pow_succ', ← Submodule.map_comp]; rfl
      _ ≤ (monodromyFil N (k - 2 * (m : ℤ))).map N := Submodule.map_mono (ih k)
      _ ≤ monodromyFil N (k - 2 * (m : ℤ) - 2) := map_monodromyFil_le N _
      _ = monodromyFil N (k - 2 * ((m + 1 : ℕ) : ℤ)) := by push_cast; ring_nf

/-- Any endomorphism `Φ` intertwining `N` up to a nonzero scalar (`Φ ∘ₗ N = c • (N ∘ₗ Φ)`)
stabilizes every step `monodromyFil N k`. -/
theorem map_monodromyFil_le_of_intertwine {Φ N : Module.End K V} {c : K} (hc : c ≠ 0)
    (hinter : Φ ∘ₗ N = c • (N ∘ₗ Φ)) (k : ℤ) :
    (monodromyFil N k).map Φ ≤ monodromyFil N k :=
  map_monodromyFil_le_of_step Φ k _ fun p q hpq u hv_ker ↦ by
    have hpow := pow_intertwine_smul hinter
    refine ker_inf_range_le_monodromyFil N hpq ⟨?_, c ^ q • Φ u, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have h1 := LinearMap.congr_fun (hpow (p + 1)) ((N ^ q) u)
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, hv_ker, map_zero] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero (p + 1) hc)
    · have h1 := LinearMap.congr_fun (hpow q) u
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1
      rw [map_smul, ← h1]

private lemma map_monodromyFil_le_of_intertwine_hom {W : Type*} [AddCommGroup W] [Module K W]
    {N₁ : Module.End K V} {N₂ : Module.End K W} (f : V →ₗ[K] W)
    (hf : f ∘ₗ N₁ = N₂ ∘ₗ f) (k : ℤ) :
    (monodromyFil N₁ k).map f ≤ monodromyFil N₂ k := by
  have hfp : ∀ m : ℕ, f ∘ₗ (N₁ ^ m) = (N₂ ^ m) ∘ₗ f := fun m ↦ by
    induction m with
    | zero => ext v; simp
    | succ m ih =>
      calc f ∘ₗ (N₁ ^ (m + 1)) = (f ∘ₗ (N₁ ^ m)) ∘ₗ N₁ := by rw [pow_succ]; rfl
        _ = (N₂ ^ m) ∘ₗ (f ∘ₗ N₁) := by rw [ih]; rfl
        _ = (N₂ ^ (m + 1)) ∘ₗ f := by rw [hf, pow_succ]; rfl
  refine map_monodromyFil_le_of_step f k _ fun p q hpq u hv_ker ↦ ?_
  refine ker_inf_range_le_monodromyFil N₂ hpq ⟨?_, f u, (LinearMap.congr_fun (hfp q) u).symm⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  simpa [hv_ker] using (LinearMap.congr_fun (hfp (p + 1)) ((N₁ ^ q) u)).symm

/-- Equivalence covariance of `monodromyFil`: a linear equivalence intertwining `N₁` and `N₂`
maps `monodromyFil N₁ k` onto `monodromyFil N₂ k`. -/
theorem map_monodromyFil_eq_of_equiv {W : Type*} [AddCommGroup W] [Module K W]
    {N₁ : Module.End K V} {N₂ : Module.End K W} (e : V ≃ₗ[K] W)
    (he : e.toLinearMap ∘ₗ N₁ = N₂ ∘ₗ e.toLinearMap) (k : ℤ) :
    (monodromyFil N₁ k).map e.toLinearMap = monodromyFil N₂ k := by
  have hsymm : e.symm.toLinearMap ∘ₗ N₂ = N₁ ∘ₗ e.symm.toLinearMap := by
    ext w; apply e.injective
    simpa using (LinearMap.congr_fun he (e.symm w)).symm
  refine le_antisymm (map_monodromyFil_le_of_intertwine_hom e.toLinearMap he k) fun w hw ↦
    ⟨e.symm w, map_monodromyFil_le_of_intertwine_hom e.symm.toLinearMap hsymm k ⟨w, hw, rfl⟩,
      e.apply_symm_apply w⟩

/-- Lowest nontrivial step: if `N ^ (r + 1) = 0`, then `M_{-r}(N) = range (N ^ r)`. -/
theorem monodromyFil_neg_eq_range {N : Module.End K V} {r : ℕ} (hN : N ^ (r + 1) = 0) :
    monodromyFil N (-(r : ℤ)) = LinearMap.range (N ^ r) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun p q ↦ iSup_le fun hpq ↦ ?_
    by_cases hqr : r + 1 ≤ q
    · have h0 : N ^ q = 0 := by rw [← Nat.add_sub_of_le hqr, pow_add, hN, zero_mul]
      rw [h0, LinearMap.range_zero, inf_bot_eq]; exact bot_le
    · have hq_eq : q = r := by omega
      subst hq_eq; exact inf_le_right
  · refine (le_inf ?_ le_rfl).trans (ker_inf_range_le_monodromyFil N (p := 0) (q := r) (by omega))
    rintro _ ⟨u, rfl⟩
    rw [pow_one, LinearMap.mem_ker]
    simpa [pow_succ', mul_apply_eq_comp] using LinearMap.congr_fun hN u

/-- Highest proper step: if `N ^ (r + 1) = 0`, then `M_{r - 1}(N) = ker (N ^ r)`. -/
theorem monodromyFil_pred_eq_ker {N : Module.End K V} {r : ℕ} (hN : N ^ (r + 1) = 0) :
    monodromyFil N ((r : ℤ) - 1) = LinearMap.ker (N ^ r) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun p q ↦ iSup_le fun hpq ↦ ?_
    cases q with
    | zero =>
      refine inf_le_left.trans fun v hv ↦ ?_
      rw [LinearMap.mem_ker] at hv ⊢
      rw [← Nat.sub_add_cancel (by omega : p + 1 ≤ r), pow_add, mul_apply_eq_comp, hv, map_zero]
    | succ q' =>
      refine inf_le_right.trans ?_
      rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker]
      have h1 : N ^ r * N ^ (q' + 1) = N ^ (r + 1) * N ^ q' := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      simpa [mul_apply_eq_comp] using
        LinearMap.congr_fun (by rw [h1, hN, zero_mul] : N ^ r * N ^ (q' + 1) = 0) u
  · cases r with
    | zero =>
      intro v hv
      rw [pow_zero, LinearMap.mem_ker, one_apply_eq_self] at hv
      rw [hv]; exact zero_mem _
    | succ r' =>
      have hle := ker_inf_range_le_monodromyFil N (p := r') (q := 0) (k := ((r' + 1 : ℕ) : ℤ) - 1)
        (by push_cast; omega)
      refine le_trans (le_inf le_rfl ?_) hle
      intro v _; exact ⟨v, by simp⟩

/-- Induced nilpotent endomorphism on `ker (N ^ r) / range (N ^ r)`. -/
private def inducedQuotEnd (N : Module.End K V) (r : ℕ) :
    Module.End K (LinearMap.ker (N ^ r) ⧸
      (LinearMap.range (N ^ r)).comap (LinearMap.ker (N ^ r)).subtype) :=
  let Ksub := LinearMap.ker (N ^ r)
  let Rsub := (LinearMap.range (N ^ r)).comap Ksub.subtype
  have hK : ∀ v ∈ Ksub, N v ∈ Ksub := fun v hv ↦ by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hv, map_zero]
  have hR : Rsub ≤ Rsub.comap (N.restrict hK) := by
    rintro ⟨v, hv⟩ ⟨u, hu⟩
    dsimp only [Submodule.coe_subtype] at hu
    change N v ∈ LinearMap.range (N ^ r)
    exact ⟨N u, by rw [← hu, ← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]⟩
  Submodule.mapQ Rsub Rsub (N.restrict hK) hR

private lemma inducedQuotEnd_pow_mk (N : Module.End K V) (r m : ℕ) (v : LinearMap.ker (N ^ r)) :
    (inducedQuotEnd N r ^ m) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ⟨(N ^ m) v.1, by
        rw [LinearMap.mem_ker]
        have := congrArg (fun f : Module.End K V ↦ f v.1) (pow_comm_end N r m)
        simpa [mul_apply_eq_comp, LinearMap.mem_ker.mp v.2, map_zero] using this⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change N ((N ^ m) v.1) = (N ^ (m + 1)) v.1
    rw [pow_succ', mul_apply_eq_comp]

private lemma inducedQuotEnd_pow_eq_zero {N : Module.End K V} {r : ℕ} :
    inducedQuotEnd N r ^ r = 0 :=
  LinearMap.ext fun x ↦ Submodule.Quotient.induction_on _ x fun v ↦ by
    rw [inducedQuotEnd_pow_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨v.1, rfl⟩

/-- Quotient descent identity for `monodromyFil` on `ker (N ^ r) / range (N ^ r)` when
`N ^ (r + 1) = 0` and `-(r : ℤ) ≤ k ≤ r - 1`. -/
private theorem monodromyFil_comap_ker_eq {N : Module.End K V} {r : ℕ} (hN : N ^ (r + 1) = 0)
    {k : ℤ} (hlo : -(r : ℤ) ≤ k) (hhi : k ≤ (r : ℤ) - 1) :
    (monodromyFil N k).comap (LinearMap.ker (N ^ r)).subtype =
      (monodromyFil (inducedQuotEnd N r) k).comap
        (Submodule.mkQ ((LinearMap.range (N ^ r)).comap (LinearMap.ker (N ^ r)).subtype)) := by
  let Ksub := LinearMap.ker (N ^ r)
  let Rsub := (LinearMap.range (N ^ r)).comap Ksub.subtype
  have hR_le : Rsub ≤ (monodromyFil N k).comap Ksub.subtype := fun v hv ↦
    monodromyFil_mono N hlo (by rw [monodromyFil_neg_eq_range hN]; exact hv)
  refine le_antisymm ?_ ?_
  · -- Direction `≤`: generators `ker (N^(p+1)) ⊓ range (N^q)` (`p - q ≤ k`) map into `M_k(N')`
    have hle_K : monodromyFil N k ≤ Ksub :=
      (monodromyFil_mono N hhi).trans (monodromyFil_pred_eq_ker hN).le
    have hgen : ∀ (p q : ℕ), (p : ℤ) - (q : ℤ) ≤ k →
        (LinearMap.ker (N ^ (p + 1)) ⊓ LinearMap.range (N ^ q)).comap Ksub.subtype ≤
          (monodromyFil (inducedQuotEnd N r) k).comap Rsub.mkQ := by
      intro p q hpq ⟨v, hvK⟩ ⟨hv_ker, u, hu⟩
      dsimp only [Submodule.coe_subtype] at hv_ker hu
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hv_ker
      change Submodule.Quotient.mk (⟨v, hvK⟩ : Ksub) ∈ monodromyFil (inducedQuotEnd N r) k
      by_cases hqr : r ≤ q
      · have hmemR : (⟨v, hvK⟩ : Ksub) ∈ Rsub :=
          ⟨(N ^ (q - r)) u, by
            dsimp only [Submodule.coe_subtype]
            rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_of_le hqr, hu]⟩
        rw [(Submodule.Quotient.mk_eq_zero _).mpr hmemR]; exact zero_mem _
      · by_cases hpqr : p + q < r
        · have huK : u ∈ Ksub := by
            rw [LinearMap.mem_ker, ← Nat.sub_add_cancel (by omega : p + 1 + q ≤ r), pow_add,
              mul_apply_eq_comp, pow_add, mul_apply_eq_comp, hu, hv_ker, map_zero]
          refine ker_inf_range_le_monodromyFil (inducedQuotEnd N r) hpq
            ⟨?_, Submodule.Quotient.mk ⟨u, huK⟩, ?_⟩
          · rw [SetLike.mem_coe, LinearMap.mem_ker, inducedQuotEnd_pow_mk,
              Submodule.Quotient.mk_eq_zero]
            change (N ^ (p + 1)) v ∈ LinearMap.range (N ^ r)
            rw [hv_ker]; exact zero_mem _
          · rw [inducedQuotEnd_pow_mk]; exact congrArg Submodule.Quotient.mk (Subtype.ext hu)
        · have hq1 : 1 ≤ q := by omega
          have hNuK : N u ∈ Ksub := by
            rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ, hN, LinearMap.zero_apply]
          refine ker_inf_range_le_monodromyFil (inducedQuotEnd N r)
            (show ((r - 1 - q : ℕ) : ℤ) - ((q - 1 : ℕ) : ℤ) ≤ k by omega)
            ⟨?_, Submodule.Quotient.mk ⟨N u, hNuK⟩, ?_⟩
          · rw [SetLike.mem_coe, LinearMap.mem_ker, inducedQuotEnd_pow_mk,
              Submodule.Quotient.mk_eq_zero]
            refine ⟨u, ?_⟩
            change (N ^ r) u = (N ^ (r - 1 - q + 1)) v
            rw [← hu, ← mul_apply_eq_comp, ← pow_add]; congr 2; omega
          · rw [inducedQuotEnd_pow_mk]
            refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
            change (N ^ (q - 1)) (N u) = v
            rw [← mul_apply_eq_comp, ← pow_succ, Nat.sub_add_cancel hq1, hu]
    have hsup : monodromyFil N k ≤ ((monodromyFil (inducedQuotEnd N r) k).comap Rsub.mkQ).map
        Ksub.subtype :=
      iSup₂_le fun p q ↦ iSup_le fun hpq v hv ↦
        ⟨⟨v, hle_K (ker_inf_range_le_monodromyFil N hpq hv)⟩, hgen p q hpq hv, rfl⟩
    intro v hv
    rcases hsup hv with ⟨w, hw, hweq⟩
    rwa [← Subtype.ext hweq]
  · -- Direction `≥`: pull back each generator `ker (N'^(p+1)) ⊓ range (N'^q)` (`p - q ≤ k`)
    have hπ_comap : monodromyFil (inducedQuotEnd N r) k ≤
        ((monodromyFil N k).comap Ksub.subtype).map Rsub.mkQ := by
      refine iSup₂_le fun p q ↦ iSup_le fun hpq ↦ ?_
      rintro _ ⟨hker', x, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨u, huK⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, inducedQuotEnd_pow_mk, inducedQuotEnd_pow_mk,
        Submodule.Quotient.mk_eq_zero] at hker'
      rcases hker' with ⟨w₂, hw₂⟩
      change (N ^ r) w₂ = (N ^ (p + 1)) ((N ^ q) u) at hw₂
      rw [← mul_apply_eq_comp, ← pow_add] at hw₂
      have hv_in_K : (N ^ q) u ∈ Ksub := by
        rw [LinearMap.mem_ker]
        simpa [mul_apply_eq_comp, LinearMap.mem_ker.mp huK] using
          congrArg (fun f : Module.End K V ↦ f u) (pow_comm_end N r q)
      suffices hv_mem : (N ^ q) u ∈ monodromyFil N k by
        exact ⟨⟨(N ^ q) u, hv_in_K⟩, hv_mem, (inducedQuotEnd_pow_mk N r q ⟨u, huK⟩).symm⟩
      by_cases hbig : r ≤ p + 1 + q
      · have h0 : (N ^ (p + 1)) ((N ^ q) u) = 0 := by
          rw [← mul_apply_eq_comp, ← pow_add, ← Nat.sub_add_cancel hbig, pow_add,
            mul_apply_eq_comp, LinearMap.mem_ker.mp huK, map_zero]
        exact ker_inf_range_le_monodromyFil N hpq ⟨h0, u, rfl⟩
      · let s : ℕ := r - (p + 1 + q)
        let u' : V := u - (N ^ s) w₂
        have hu'_ker : (N ^ (p + 1)) ((N ^ q) u') = 0 := by
          simp only [u', map_sub]
          rw [← mul_apply_eq_comp, ← pow_add, ← mul_apply_eq_comp, ← pow_add, ← mul_apply_eq_comp,
            ← pow_add, Nat.add_sub_of_le (by omega : p + 1 + q ≤ r), hw₂, sub_self]
        have hpart1 : (N ^ q) u' ∈ monodromyFil N k :=
          ker_inf_range_le_monodromyFil N hpq ⟨hu'_ker, u', rfl⟩
        have hpart2 : (N ^ (q + s)) w₂ ∈ monodromyFil N k := by
          refine ker_inf_range_le_monodromyFil N
            (show ((p + 1 : ℕ) : ℤ) - ((q + s : ℕ) : ℤ) ≤ k by omega) ⟨?_, w₂, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_add,
            show p + 1 + 1 + (q + s) = r + 1 by omega, hN, LinearMap.zero_apply]
        have hdecomp : (N ^ q) u = (N ^ q) u' + (N ^ (q + s)) w₂ := by
          simp only [u', map_sub, pow_add, mul_apply_eq_comp, sub_add_cancel]
        rw [hdecomp]; exact add_mem hpart1 hpart2
    intro v hv
    rcases hπ_comap hv with ⟨w, hw, hweq⟩
    have hdiff : v - w ∈ Rsub := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change Rsub.mkQ (v - w) = 0; rw [map_sub, hweq, sub_self]
    rw [show v = w + (v - w) by abel]
    exact add_mem hw (hR_le hdiff)

/-- Induced map `N^k : Gr_k^M(N) →ₗ[K] Gr_{-k}^M(N)` for `k : ℕ`. -/
@[expose]
def monodromyGrShiftMap (N : Module.End K V) (k : ℕ) :
    monodromyGr N (k : ℤ) →ₗ[K] monodromyGr N (-(k : ℤ)) :=
  have hmap1 : ∀ x ∈ monodromyFil N (k : ℤ), (N ^ k) x ∈ monodromyFil N (-(k : ℤ)) := fun x hx ↦ by
    have h := map_pow_monodromyFil_le N k (k : ℤ) ⟨x, hx, rfl⟩
    rwa [show (k : ℤ) - 2 * (k : ℤ) = -(k : ℤ) by ring] at h
  have hmap2 :
      (monodromyFil N ((k : ℤ) - 1)).comap (monodromyFil N (k : ℤ)).subtype ≤
        ((monodromyFil N (-(k : ℤ) - 1)).comap (monodromyFil N (-(k : ℤ))).subtype).comap
          ((N ^ k).restrict hmap1) := fun x hx ↦ by
    change (N ^ k) x.1 ∈ monodromyFil N (-(k : ℤ) - 1)
    have h := map_pow_monodromyFil_le N k ((k : ℤ) - 1) ⟨x.1, hx, rfl⟩
    rwa [show (k : ℤ) - 1 - 2 * (k : ℤ) = -(k : ℤ) - 1 by ring] at h
  Submodule.mapQ _ _ ((N ^ k).restrict hmap1) hmap2

@[simp]
lemma monodromyGrShiftMap_mk (N : Module.End K V) (k : ℕ) (x : monodromyFil N (k : ℤ)) :
    monodromyGrShiftMap N k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(N ^ k) x.1, by
        have h := map_pow_monodromyFil_le N k (k : ℤ) ⟨x.1, x.2, rfl⟩
        rwa [show (k : ℤ) - 2 * (k : ℤ) = -(k : ℤ) by ring] at h⟩ := rfl

/-- Direct surjectivity of `monodromyGrShiftMap N k` (valid without nilpotency or finiteness). -/
theorem monodromyGrShiftMap_surjective (N : Module.End K V) (k : ℕ) :
    Function.Surjective (monodromyGrShiftMap N k) := by
  have hrange : monodromyFil N (-(k : ℤ)) ≤ (monodromyFil N (k : ℤ)).map (N ^ k) := by
    refine iSup₂_le fun p q ↦ iSup_le fun hpq ↦ ?_
    rintro _ ⟨hv_ker, u, rfl⟩
    refine ⟨(N ^ (q - k)) u, ?_,
      by rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_of_le (by omega : k ≤ q)]⟩
    refine ker_inf_range_le_monodromyFil N (p := p + k) (q := q - k) (by omega) ⟨?_, u, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hv_ker ⊢
    rw [← mul_apply_eq_comp, ← pow_add, show p + k + 1 + (q - k) = p + 1 + q by omega,
      pow_add, mul_apply_eq_comp, hv_ker]
  intro y
  rcases Submodule.Quotient.mk_surjective _ y with ⟨⟨v, hv⟩, rfl⟩
  rcases hrange hv with ⟨z, hz, hzv⟩
  refine ⟨Submodule.Quotient.mk ⟨z, hz⟩, ?_⟩
  rw [monodromyGrShiftMap_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hzv)

/-- Injectivity of `monodromyGrShiftMap N k` for any nilpotent endomorphism `N` (`N ^ d = 0`). -/
theorem monodromyGrShiftMap_injective {d : ℕ} :
    ∀ {V : Type*} [AddCommGroup V] [Module K V] {N : Module.End K V},
      N ^ d = 0 → ∀ k : ℕ, Function.Injective (monodromyGrShiftMap N k) := by
  induction d with
  | zero =>
    intro V _ _ N hN k x y _
    have hV0 : ∀ v : V, v = 0 := fun v ↦ by simpa using LinearMap.congr_fun hN v
    rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨vx, _⟩, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ y with ⟨⟨vy, _⟩, rfl⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext ((hV0 vx).trans (hV0 vy).symm))
  | succ r ih =>
    intro V _ _ N hN k
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨v, hv⟩, rfl⟩
    rw [monodromyGrShiftMap_mk, Submodule.Quotient.mk_eq_zero] at hx
    change (N ^ k) v ∈ monodromyFil N (-(k : ℤ) - 1) at hx
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    change v ∈ monodromyFil N ((k : ℤ) - 1)
    by_cases hkr : r < k
    · rw [monodromyFil_eq_top hN (by omega)]; trivial
    · by_cases hkeq : k = r
      · subst hkeq
        rw [monodromyFil_eq_bot hN (by omega), Submodule.mem_bot] at hx
        rw [monodromyFil_pred_eq_ker hN]; exact hx
      · have hvK : v ∈ LinearMap.ker (N ^ r) :=
          ((monodromyFil_mono N (by omega : (k : ℤ) ≤ (r : ℤ) - 1)).trans
            (monodromyFil_pred_eq_ker hN).le) hv
        let Ksub := LinearMap.ker (N ^ r)
        let π := Submodule.mkQ ((LinearMap.range (N ^ r)).comap Ksub.subtype)
        let N' := inducedQuotEnd N r
        have hdesc_hi := monodromyFil_comap_ker_eq hN (k := (k : ℤ)) (by omega) (by omega)
        have hdesc_lo := monodromyFil_comap_ker_eq hN (k := (k : ℤ) - 1) (by omega) (by omega)
        have hdesc_neg := monodromyFil_comap_ker_eq hN (k := -(k : ℤ) - 1) (by omega) (by omega)
        have hv' : π ⟨v, hvK⟩ ∈ monodromyFil N' (k : ℤ) := by
          have : (⟨v, hvK⟩ : Ksub) ∈ (monodromyFil N (k : ℤ)).comap Ksub.subtype := hv
          rwa [hdesc_hi] at this
        have hNkvK : (N ^ k) v ∈ Ksub := by
          rw [LinearMap.mem_ker]
          simpa [mul_apply_eq_comp, LinearMap.mem_ker.mp hvK] using
            congrArg (fun f : Module.End K V ↦ f v) (pow_comm_end N r k)
        have hNkv' : (N' ^ k) (π ⟨v, hvK⟩) ∈ monodromyFil N' (-(k : ℤ) - 1) := by
          have : (⟨(N ^ k) v, hNkvK⟩ : Ksub) ∈ (monodromyFil N (-(k : ℤ) - 1)).comap Ksub.subtype :=
            hx
          rw [hdesc_neg] at this
          simpa [N', π, inducedQuotEnd_pow_mk N r k ⟨v, hvK⟩] using this
        have hker' : monodromyGrShiftMap N' k (Submodule.Quotient.mk ⟨π ⟨v, hvK⟩, hv'⟩) = 0 := by
          rw [monodromyGrShiftMap_mk, Submodule.Quotient.mk_eq_zero]; exact hNkv'
        have hz' : Submodule.Quotient.mk ⟨π ⟨v, hvK⟩, hv'⟩ =
            (0 : monodromyGr N' (k : ℤ)) :=
          ih inducedQuotEnd_pow_eq_zero k (by rw [hker', map_zero])
        rw [Submodule.Quotient.mk_eq_zero] at hz'
        have : (⟨v, hvK⟩ : Ksub) ∈ (monodromyFil N' ((k : ℤ) - 1)).comap π := hz'
        rwa [← hdesc_lo] at this

/-- **Deligne Hard Lefschetz Isomorphism (Weil II, Prop. 1.6.1)**: for any nilpotent endomorphism
`N : Module.End K V` (`IsNilpotent N`) and every `k : ℕ`, `N ^ k` induces a canonical `K`-linear
isomorphism `Gr_k^M(N) ≃ₗ[K] Gr_{-k}^M(N)`. -/
@[expose]
def hardLefschetzEquiv (N : Module.End K V) (hN : IsNilpotent N) (k : ℕ) :
    monodromyGr N (k : ℤ) ≃ₗ[K] monodromyGr N (-(k : ℤ)) :=
  LinearEquiv.ofBijective (monodromyGrShiftMap N k)
    ⟨monodromyGrShiftMap_injective hN.choose_spec k, monodromyGrShiftMap_surjective N k⟩

/-- **Uniqueness of Deligne's Monodromy Filtration (Weil II, Prop. 1.6.1)**: any increasing,
exhaustive, separated filtration `W : ℤ → Submodule K V` satisfying `(W k).map N ≤ W (k - 2)` and
Hard Lefschetz bijectivity `N^k : W_k / W_{k-1} ≃ W_{-k} / W_{-k-1}` for all `k : ℕ` coincides with
`monodromyFil N`. -/
theorem monodromyFil_unique {N : Module.End K V} {d : ℕ} (hN : N ^ d = 0)
    (W : ℤ → Submodule K V)
    (hmono : ∀ {k₁ k₂ : ℤ}, k₁ ≤ k₂ → W k₁ ≤ W k₂)
    (htop : ∃ B : ℕ, ∀ k : ℤ, (B : ℤ) ≤ k → W k = ⊤)
    (hbot : ∃ B : ℕ, ∀ k : ℤ, k ≤ -(B : ℤ) → W k = ⊥)
    (hshift : ∀ k : ℤ, (W k).map N ≤ W (k - 2))
    (hlefs : ∀ k : ℕ,
      (∀ v ∈ W (k : ℤ), (N ^ k) v ∈ W (-(k : ℤ) - 1) → v ∈ W ((k : ℤ) - 1)) ∧
      (∀ v ∈ W (-(k : ℤ)), ∃ u ∈ W (k : ℤ), v - (N ^ k) u ∈ W (-(k : ℤ) - 1))) :
    ∀ k : ℤ, W k = monodromyFil N k := by
  induction d generalizing V with
  | zero =>
    have hV0 : ∀ v : V, v = 0 := fun v ↦ by simpa using LinearMap.congr_fun hN v
    intro k; ext v; rw [hV0 v]; exact ⟨fun _ ↦ zero_mem _, fun _ ↦ zero_mem _⟩
  | succ r ih =>
    have hpow_shift : ∀ (m : ℕ) (k : ℤ), (W k).map (N ^ m) ≤ W (k - 2 * (m : ℤ)) := fun m ↦ by
      induction m with
      | zero =>
        intro k; simp only [pow_zero, Nat.cast_zero, mul_zero, sub_zero]
        rintro _ ⟨v, hv, rfl⟩; exact hv
      | succ m ihm =>
        intro k
        calc (W k).map (N ^ (m + 1)) = ((W k).map (N ^ m)).map N := by
              rw [pow_succ', ← Submodule.map_comp]; rfl
          _ ≤ (W (k - 2 * (m : ℤ))).map N := Submodule.map_mono (ihm k)
          _ ≤ W (k - 2 * (m : ℤ) - 2) := hshift _
          _ = W (k - 2 * ((m + 1 : ℕ) : ℤ)) := by push_cast; ring_nf
    -- Step 1: `W k = ⊤` for `k ≥ r` and `W k = ⊥` for `k < -r`
    have hW_top : ∀ k : ℤ, (r : ℤ) ≤ k → W k = ⊤ := by
      rcases htop with ⟨B, hB⟩
      have hdesc : ∀ m : ℕ, ∀ k : ℤ, (r : ℤ) ≤ k → k ≤ (B : ℤ) → (B : ℤ) - k ≤ (m : ℤ) →
          W k = ⊤ := fun m ↦ by
        induction m with
        | zero => intro k _ _ h0; exact hB k (by omega)
        | succ m ihm =>
          intro k hkr _hkB hm
          have hW1 : W (k + 1) = ⊤ :=
            if h : (B : ℤ) ≤ k + 1 then hB (k + 1) h
            else ihm (k + 1) (by omega) (by omega) (by omega)
          have hNk1 : N ^ (k + 1).toNat = 0 := by
            rw [← Nat.add_sub_of_le (by omega : r + 1 ≤ (k + 1).toNat), pow_add, hN, zero_mul]
          rw [eq_top_iff]; intro v _
          have h1 := (hlefs (k + 1).toNat).1 v (by
            rw [Int.toNat_of_nonneg (by omega), hW1]; trivial)
            (by rw [hNk1, LinearMap.zero_apply]; exact zero_mem _)
          rwa [show ((k + 1).toNat : ℤ) - 1 = k by rw [Int.toNat_of_nonneg (by omega)]; ring] at h1
      intro k hkr
      exact if h : (B : ℤ) ≤ k then hB k h
        else hdesc ((B : ℤ) - k).toNat k hkr (by omega) (by omega)
    have hW_bot : ∀ k : ℤ, k ≤ -(r : ℤ) - 1 → W k = ⊥ := by
      rcases hbot with ⟨B, hB⟩
      have hasc : ∀ m : ℕ, ∀ k : ℤ, k ≤ -(r : ℤ) - 1 → -(B : ℤ) ≤ k → k + (B : ℤ) ≤ (m : ℤ) →
          W k = ⊥ := fun m ↦ by
        induction m with
        | zero => intro k _ _ h0; exact hB k (by omega)
        | succ m ihm =>
          intro k hkr _hBk hm
          have hprev : W (k - 1) = ⊥ :=
            if h : k - 1 ≤ -(B : ℤ) then hB (k - 1) h
            else ihm (k - 1) (by omega) (by omega) (by omega)
          have hNk : N ^ (-k).toNat = 0 := by
            rw [← Nat.add_sub_of_le (by omega : r + 1 ≤ (-k).toNat), pow_add, hN, zero_mul]
          rw [eq_bot_iff]; intro v hv
          have hk_eq : -((-k).toNat : ℤ) = k := by rw [Int.toNat_of_nonneg (by omega)]; ring
          obtain ⟨u, -, hdiff⟩ := (hlefs (-k).toNat).2 v (by rwa [hk_eq])
          rwa [hNk, LinearMap.zero_apply, sub_zero, hk_eq, hprev] at hdiff
      intro k hkr
      exact if h : k ≤ -(B : ℤ) then hB k h
        else hasc (k + (B : ℤ)).toNat k hkr (by omega) (by omega)
    -- Handle `r = 0` (`N = 0`) immediately so `1 ≤ r` holds in Step 3
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · intro k
      have hN0 : N = 0 := by simpa using hN
      subst hN0; rw [monodromyFil_zero]
      by_cases hk : 0 ≤ k
      · simp only [hk, ↓reduceIte]; exact hW_top k (by simpa using hk)
      · simp only [hk, ↓reduceIte]; exact hW_bot k (by omega)
    -- Step 2: `W (r - 1) = ker (N ^ r)` and `W (-r) = range (N ^ r)`
    have hW_pred : W ((r : ℤ) - 1) = LinearMap.ker (N ^ r) := by
      ext v
      refine ⟨fun hv ↦ ?_, fun hv ↦ (hlefs r).1 v (by rw [hW_top r le_rfl]; trivial)
        (by rw [LinearMap.mem_ker.mp hv]; exact zero_mem _)⟩
      have h1 := hpow_shift r ((r : ℤ) - 1) ⟨v, hv, rfl⟩
      rwa [show (r : ℤ) - 1 - 2 * (r : ℤ) = -(r : ℤ) - 1 by ring, hW_bot _ le_rfl] at h1
    have hW_neg : W (-(r : ℤ)) = LinearMap.range (N ^ r) := by
      ext v
      refine ⟨fun hv ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
      · obtain ⟨u, -, hdiff⟩ := (hlefs r).2 v hv
        rw [hW_bot (-(r : ℤ) - 1) le_rfl, Submodule.mem_bot, sub_eq_zero] at hdiff
        exact ⟨u, hdiff.symm⟩
      · rw [← hu]
        have h1 := hpow_shift r (r : ℤ) ⟨u, by rw [hW_top r le_rfl]; trivial, rfl⟩
        rwa [show (r : ℤ) - 2 * (r : ℤ) = -(r : ℤ) by ring] at h1
    -- Step 3: Descend to `ker (N ^ r) / range (N ^ r)` and apply IH (`1 ≤ r`)
    let Ksub := LinearMap.ker (N ^ r)
    let Rsub := (LinearMap.range (N ^ r)).comap Ksub.subtype
    let π := Submodule.mkQ Rsub
    let W' : ℤ → Submodule K (Ksub ⧸ Rsub) := fun k ↦
      if k < -(r : ℤ) then ⊥ else if (r : ℤ) - 1 ≤ k then ⊤ else ((W k).comap Ksub.subtype).map π
    have hW'_mono : ∀ {k₁ k₂ : ℤ}, k₁ ≤ k₂ → W' k₁ ≤ W' k₂ := by
      intro k₁ k₂ h12; dsimp only [W']
      split_ifs <;> try exact bot_le
      all_goals try exact le_top
      all_goals try omega
      exact Submodule.map_mono (Submodule.comap_mono (hmono h12))
    have hW'_eq_comap : ∀ k : ℤ, -(r : ℤ) ≤ k → k ≤ (r : ℤ) - 1 →
        (W' k).comap π = (W k).comap Ksub.subtype := by
      intro k hlo hhi
      by_cases htop' : k = (r : ℤ) - 1
      · subst htop'
        have h1 : W' ((r : ℤ) - 1) = ⊤ := by simp [W', show ¬ ((r : ℤ) - 1 < -(r : ℤ)) by omega]
        rw [h1, Submodule.comap_top, hW_pred]; ext ⟨v, hv⟩; simp [Ksub]
      · have h1 : W' k = ((W k).comap Ksub.subtype).map π := by
          dsimp only [W']; simp [show ¬ (k < -(r : ℤ)) by omega, show ¬ ((r : ℤ) - 1 ≤ k) by omega]
        rw [h1, Submodule.comap_map_eq_self]
        intro v hv
        rw [Submodule.ker_mkQ] at hv
        exact hmono hlo (by rw [hW_neg]; exact hv)
    have hW'_shift : ∀ k : ℤ, (W' k).map (inducedQuotEnd N r) ≤ W' (k - 2) := by
      intro k
      by_cases h1 : k < -(r : ℤ)
      · rw [show W' k = ⊥ by simp [W', h1], Submodule.map_bot]; exact bot_le
      · by_cases h3 : (r : ℤ) - 1 ≤ k - 2
        · have htop2 : W' (k - 2) = ⊤ := by
            have hnot : ¬ (k - 2 < -(r : ℤ)) := by omega
            simp only [W', hnot, h3, ↓reduceIte]
          rw [htop2]; exact le_top
        · rintro _ ⟨x, hx, rfl⟩
          rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨v, hvK⟩, rfl⟩
          have hvW : v ∈ W (min k ((r : ℤ) - 1)) := by
            by_cases h2 : (r : ℤ) - 1 ≤ k
            · rw [min_eq_right h2, hW_pred]; exact hvK
            · rw [min_eq_left (le_of_not_ge h2)]
              have : (⟨v, hvK⟩ : Ksub) ∈ (W' k).comap π := hx
              rwa [hW'_eq_comap k (by omega) (by omega)] at this
          have hNvW : N v ∈ W (k - 2) :=
            hmono (by omega : min k ((r : ℤ) - 1) - 2 ≤ k - 2) (hshift _ ⟨v, hvW, rfl⟩)
          have hstep1 : inducedQuotEnd N r (Submodule.Quotient.mk ⟨v, hvK⟩) =
              Submodule.Quotient.mk ⟨N v, by
                rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ, pow_succ',
                  mul_apply_eq_comp, LinearMap.mem_ker.mp hvK, map_zero]⟩ := by
            have := inducedQuotEnd_pow_mk N r 1 ⟨v, hvK⟩
            simpa only [pow_one] using this
          rw [hstep1]
          by_cases hneg : k - 2 < -(r : ℤ)
          · rw [hW_bot (k - 2) (by omega), Submodule.mem_bot] at hNvW
            have h0 : (Submodule.Quotient.mk (⟨N v, by
                rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ, pow_succ',
                  mul_apply_eq_comp, LinearMap.mem_ker.mp hvK, map_zero]⟩ : Ksub) :
                Ksub ⧸ Rsub) = 0 := by
              rw [Submodule.Quotient.mk_eq_zero]
              change N v ∈ LinearMap.range (N ^ r); rw [hNvW]; exact zero_mem _
            rw [h0]; exact zero_mem _
          · have hNvK : N v ∈ Ksub := by
              rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ, pow_succ',
                mul_apply_eq_comp, LinearMap.mem_ker.mp hvK, map_zero]
            have hmem : (⟨N v, hNvK⟩ : Ksub) ∈ (W' (k - 2)).comap π := by
              rw [hW'_eq_comap (k - 2) (by omega) (by omega)]; exact hNvW
            exact hmem
    have hW'_lefs : ∀ k : ℕ,
        (∀ x ∈ W' (k : ℤ), (inducedQuotEnd N r ^ k) x ∈ W' (-(k : ℤ) - 1) → x ∈ W' ((k : ℤ) - 1)) ∧
        (∀ x ∈ W' (-(k : ℤ)), ∃ u ∈ W' (k : ℤ),
          x - (inducedQuotEnd N r ^ k) u ∈ W' (-(k : ℤ) - 1)) := by
      intro k
      by_cases hkr : r ≤ k
      · refine ⟨fun x _ _ ↦ ?_, fun x hx ↦ ?_⟩
        · have htop_k : W' ((k : ℤ) - 1) = ⊤ := by
            have hnot : ¬ ((k : ℤ) - 1 < -(r : ℤ)) := by omega
            have hge : (r : ℤ) - 1 ≤ (k : ℤ) - 1 := by omega
            simp only [W', hnot, hge, ↓reduceIte]
          rw [htop_k]; trivial
        · have hbot_k : W' (-(k : ℤ)) = ⊥ := by
            by_cases hkr' : r < k
            · have hlt : -(k : ℤ) < -(r : ℤ) := by omega
              simp only [W', hlt, ↓reduceIte]
            · have hkeq : k = r := by omega
              rw [hkeq, eq_bot_iff]; intro z hz
              rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨v, hvK⟩, rfl⟩
              have hvR : v ∈ LinearMap.range (N ^ r) := by
                have : (⟨v, hvK⟩ : Ksub) ∈ (W (-(r : ℤ))).comap Ksub.subtype := by
                  rwa [← hW'_eq_comap (-(r : ℤ)) le_rfl (by omega)]
                rwa [hW_neg] at this
              exact (Submodule.Quotient.mk_eq_zero _).mpr hvR
          rw [hbot_k, Submodule.mem_bot] at hx
          exact ⟨0, zero_mem _, by rw [hx, map_zero, sub_zero]; exact zero_mem _⟩
      · refine ⟨fun x hx hNx ↦ ?_, fun x hx ↦ ?_⟩
        · rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨v, hvK⟩, rfl⟩
          have hvW : v ∈ W (k : ℤ) := by
            have : (⟨v, hvK⟩ : Ksub) ∈ (W' (k : ℤ)).comap π := hx
            rwa [hW'_eq_comap (k : ℤ) (by omega) (by omega)] at this
          have hNkvK : (N ^ k) v ∈ Ksub := by
            rw [LinearMap.mem_ker]
            simpa [mul_apply_eq_comp, LinearMap.mem_ker.mp hvK] using
              congrArg (fun f : Module.End K V ↦ f v) (pow_comm_end N r k)
          have hNkvW : (N ^ k) v ∈ W (-(k : ℤ) - 1) := by
            have : (⟨(N ^ k) v, hNkvK⟩ : Ksub) ∈ (W' (-(k : ℤ) - 1)).comap π := by
              simpa [π, inducedQuotEnd_pow_mk N r k ⟨v, hvK⟩] using hNx
            rwa [hW'_eq_comap (-(k : ℤ) - 1) (by omega) (by omega)] at this
          have : (⟨v, hvK⟩ : Ksub) ∈ (W' ((k : ℤ) - 1)).comap π := by
            rw [hW'_eq_comap ((k : ℤ) - 1) (by omega) (by omega)]; exact (hlefs k).1 v hvW hNkvW
          exact this
        · rcases Submodule.Quotient.mk_surjective _ x with ⟨⟨v, hvK⟩, rfl⟩
          have hvW : v ∈ W (-(k : ℤ)) := by
            have : (⟨v, hvK⟩ : Ksub) ∈ (W' (-(k : ℤ))).comap π := hx
            rwa [hW'_eq_comap (-(k : ℤ)) (by omega) (by omega)] at this
          obtain ⟨u, huW, hdiff⟩ := (hlefs k).2 v hvW
          have huK : u ∈ Ksub := by
            change u ∈ LinearMap.ker (N ^ r); rw [← hW_pred]; exact hmono (by omega) huW
          have hu' : Submodule.Quotient.mk (⟨u, huK⟩ : Ksub) ∈ W' (k : ℤ) := by
            change (⟨u, huK⟩ : Ksub) ∈ (W' (k : ℤ)).comap π
            rw [hW'_eq_comap (k : ℤ) (by omega) (by omega)]; exact huW
          refine ⟨Submodule.Quotient.mk ⟨u, huK⟩, hu', ?_⟩
          have hNkuK : (N ^ k) u ∈ Ksub := by
            rw [LinearMap.mem_ker]
            simpa [mul_apply_eq_comp, LinearMap.mem_ker.mp huK] using
              congrArg (fun f : Module.End K V ↦ f u) (pow_comm_end N r k)
          have hmem : (⟨v - (N ^ k) u, sub_mem hvK hNkuK⟩ : Ksub) ∈
              (W' (-(k : ℤ) - 1)).comap π := by
            rw [hW'_eq_comap (-(k : ℤ) - 1) (by omega) (by omega)]; exact hdiff
          rw [inducedQuotEnd_pow_mk N r k ⟨u, huK⟩]
          change Submodule.Quotient.mk (⟨v, hvK⟩ : Ksub) -
              Submodule.Quotient.mk (⟨(N ^ k) u, hNkuK⟩ : Ksub) ∈ W' (-(k : ℤ) - 1)
          rw [← Submodule.Quotient.mk_sub]
          exact hmem
    have hW'_eq : ∀ k : ℤ, W' k = monodromyFil (inducedQuotEnd N r) k :=
      ih inducedQuotEnd_pow_eq_zero W' hW'_mono
        ⟨r, fun k hk ↦ by
          have hnot : ¬ (k < -(r : ℤ)) := by omega
          have hge : (r : ℤ) - 1 ≤ k := by omega
          simp only [W', hnot, hge, ↓reduceIte]⟩
        ⟨r + 1, fun k hk ↦ by
          have hlt : k < -(r : ℤ) := by omega
          simp only [W', hlt, ↓reduceIte]⟩
        hW'_shift hW'_lefs
    intro k
    by_cases hhi : (r : ℤ) ≤ k
    · rw [hW_top k hhi, monodromyFil_eq_top hN (by push_cast; omega)]
    · by_cases hlo : k ≤ -(r : ℤ) - 1
      · rw [hW_bot k hlo, monodromyFil_eq_bot hN (by push_cast; omega)]
      · have hle_W : W k ≤ Ksub := by
          change W k ≤ LinearMap.ker (N ^ r); rw [← hW_pred]; exact hmono (by omega)
        have hle_M : monodromyFil N k ≤ Ksub := by
          change monodromyFil N k ≤ LinearMap.ker (N ^ r)
          rw [← monodromyFil_pred_eq_ker hN]; exact monodromyFil_mono N (by omega)
        have hcomap : (W k).comap Ksub.subtype = (monodromyFil N k).comap Ksub.subtype := by
          rw [← hW'_eq_comap k (by omega) (by omega), hW'_eq k,
            ← monodromyFil_comap_ker_eq hN (by omega) (by omega)]
        ext v
        exact ⟨fun hv ↦ by
            have : (⟨v, hle_W hv⟩ : Ksub) ∈ (W k).comap Ksub.subtype := hv
            rwa [hcomap] at this,
          fun hv ↦ by
            have : (⟨v, hle_M hv⟩ : Ksub) ∈ (monodromyFil N k).comap Ksub.subtype := hv
            rwa [← hcomap] at this⟩

end DeligneFiltration

/-! ### Section 2: Graded Frobenius Endomorphisms, Charpoly Factorization & Purity -/

section MonodromyPurity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma charpoly_eq_one_of_subsingleton {W : Type*} [AddCommGroup W] [Module K W]
    [Module.Finite K W] [Subsingleton W] (f : Module.End K W) : f.charpoly = 1 := by
  let b := Module.finBasis K W
  rw [← LinearMap.charpoly_toMatrix f b]
  have h0 : Module.finrank K W = 0 := Module.finrank_zero_of_subsingleton
  have : IsEmpty (Fin (Module.finrank K W)) := by rw [h0]; infer_instance
  simp [Matrix.charpoly]

private lemma charpoly_natDegree_eq_finrank {W : Type*} [AddCommGroup W] [Module K W]
    [Module.Finite K W] (f : Module.End K W) : f.charpoly.natDegree = Module.finrank K W := by
  let b := Module.finBasis K W
  rw [← LinearMap.charpoly_toMatrix f b, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

private def quotEquivOfEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {P₁ : Submodule K V₁} {P₂ : Submodule K V₂}
    (e : V₁ ≃ₗ[K] V₂) (hP : P₁.map e.toLinearMap = P₂) : (V₁ ⧸ P₁) ≃ₗ[K] (V₂ ⧸ P₂) :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ P₁ P₂ e.toLinearMap (by rw [← Submodule.map_le_iff_le_comap, hP]))
    (Submodule.mapQ P₂ P₁ e.symm.toLinearMap (by
      rw [← Submodule.map_le_iff_le_comap, ← hP]
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩; simpa using hv))
    (LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun _ ↦ by
      simp [Submodule.mapQ_apply])
    (LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun _ ↦ by
      simp [Submodule.mapQ_apply])

private def subEqEquiv {P₁ P₂ : Submodule K V} (h : P₁ = P₂) : P₁ ≃ₗ[K] P₂ where
  toFun x := ⟨x.1, h ▸ x.2⟩; invFun y := ⟨y.1, h.symm ▸ y.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

/-- Induced Frobenius endomorphism `grFrobEnd N Φ hΦ k : End K (Gr_k^M)` on the `k`-th graded
piece of `monodromyFil N`. -/
@[expose]
def grFrobEnd (N Φ : Module.End K V) (hΦ : ∀ k : ℤ, (monodromyFil N k).map Φ ≤ monodromyFil N k)
    (k : ℤ) : Module.End K (monodromyGr N k) :=
  have h1 : ∀ x ∈ monodromyFil N k, Φ x ∈ monodromyFil N k := fun x hx ↦ hΦ k ⟨x, hx, rfl⟩
  have h2 : (monodromyFil N (k - 1)).comap (monodromyFil N k).subtype ≤
      ((monodromyFil N (k - 1)).comap (monodromyFil N k).subtype).comap (Φ.restrict h1) :=
    fun x hx ↦ hΦ (k - 1) ⟨x.1, hx, rfl⟩
  Submodule.mapQ _ _ (Φ.restrict h1) h2

@[simp]
lemma grFrobEnd_mk (N Φ : Module.End K V)
    (hΦ : ∀ k : ℤ, (monodromyFil N k).map Φ ≤ monodromyFil N k) (k : ℤ) (x : monodromyFil N k) :
    grFrobEnd N Φ hΦ k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨Φ x.1, hΦ k ⟨x.1, x.2, rfl⟩⟩ := rfl

/-- Hard Lefschetz intertwining on graded pieces: if `Φ ∘ₗ N = c • (N ∘ₗ Φ)` (`c ≠ 0`), then
`grFrobEnd (-k) ∘ₗ hardLefschetzEquiv k = (c ^ k) • (hardLefschetzEquiv k ∘ₗ grFrobEnd k)`. -/
theorem hardLefschetzEquiv_intertwine_grFrobEnd {Φ N : Module.End K V} {c : K} (hc : c ≠ 0)
    (hinter : Φ ∘ₗ N = c • (N ∘ₗ Φ)) (hN : IsNilpotent N) (k : ℕ) :
    let hΦ := map_monodromyFil_le_of_intertwine hc hinter
    grFrobEnd N Φ hΦ (-(k : ℤ)) ∘ₗ (hardLefschetzEquiv N hN k).toLinearMap =
      (c ^ k) • ((hardLefschetzEquiv N hN k).toLinearMap ∘ₗ grFrobEnd N Φ hΦ (k : ℤ)) := by
  intro hΦ
  refine LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun x ↦ ?_
  have h1 := LinearMap.congr_fun (pow_intertwine_smul hinter k) x.1
  have hmemR : (N ^ k) (Φ x.1) ∈ monodromyFil N (-(k : ℤ)) := by
    have h := map_pow_monodromyFil_le N k (k : ℤ) ⟨Φ x.1, hΦ (k : ℤ) ⟨x.1, x.2, rfl⟩, rfl⟩
    rwa [show (k : ℤ) - 2 * (k : ℤ) = -(k : ℤ) by ring] at h
  have hsm : (Submodule.Quotient.mk (c ^ k • (⟨(N ^ k) (Φ x.1), hmemR⟩ :
      monodromyFil N (-(k : ℤ)))) : monodromyGr N (-(k : ℤ))) =
      c ^ k • Submodule.Quotient.mk (⟨(N ^ k) (Φ x.1), hmemR⟩ : monodromyFil N (-(k : ℤ))) :=
    (Submodule.mkQ _).map_smul (c ^ k) _
  exact (congrArg Submodule.Quotient.mk (Subtype.ext h1)).trans hsm

/-- Characteristic polynomial multiplicativity for an invariant submodule `W ≤ V`:
`f.charpoly = (f.restrict hW).charpoly * (Submodule.mapQ W W f hW').charpoly`. -/
theorem charpoly_eq_mul_restrict_mapQ [Module.Finite K V] (f : Module.End K V)
    (W : Submodule K V) (hW : ∀ v ∈ W, f v ∈ W) :
    f.charpoly = (f.restrict hW).charpoly *
      (Submodule.mapQ W W f (fun v hv ↦ hW v hv)).charpoly := by
  classical
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  let eProd : (W × U) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl W U hWU
  let eQ : U ≃ₗ[K] (V ⧸ W) := (Submodule.quotientEquivOfIsCompl W U hWU).symm
  have heProd_apply : ∀ (p : W × U), eProd p = (p.1 : V) + (p.2 : V) := fun _ ↦ rfl
  let bW := Module.finBasis K W
  let bU := Module.finBasis K U
  let b : Module.Basis (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K U)) K V :=
    (bW.prod bU).map eProd
  let M := LinearMap.toMatrix b b f
  have hM_def : M = Matrix.fromBlocks
      (LinearMap.toMatrix bW bW (f.restrict hW))
      (Matrix.of fun i j ↦ bW.repr (eProd.symm (f (bU j))).1 i)
      0
      (LinearMap.toMatrix bU bU (eQ.symm.conj (Submodule.mapQ W W f (fun v hv ↦ hW v hv)))) := by
    have hfW : ∀ j, eProd.symm (f (eProd (bW j, 0))) = (f.restrict hW (bW j), 0) := fun j ↦ by
      apply eProd.injective
      rw [eProd.apply_symm_apply, heProd_apply, heProd_apply]
      simp
    have hb_inl : ∀ j, b (Sum.inl j) = eProd (bW j, 0) := fun j ↦ by
      simp [b, Module.Basis.map_apply, Module.Basis.prod_apply]
    have hb_inr : ∀ j, b (Sum.inr j) = (bU j : V) := fun j ↦ by
      rw [Module.Basis.map_apply, Module.Basis.prod_apply]
      change (0 : V) + (bU j : V) = (bU j : V)
      simp
    have hbrepr_inl : ∀ (v : V) (i : Fin (Module.finrank K W)),
        b.repr v (Sum.inl i) = bW.repr (eProd.symm v).1 i := fun v i ↦ by
      simp [b, Module.Basis.map_repr, Module.Basis.prod_repr_inl]
    have hbrepr_inr : ∀ (v : V) (i : Fin (Module.finrank K U)),
        b.repr v (Sum.inr i) = bU.repr (eProd.symm v).2 i := fun v i ↦ by
      simp [b, Module.Basis.map_repr, Module.Basis.prod_repr_inr]
    ext r c
    rcases r with i | i <;> rcases c with j | j
    · rw [Matrix.fromBlocks_apply₁₁]
      simp only [M, LinearMap.toMatrix_apply, hb_inl, hbrepr_inl, hfW]
    · rw [Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      simp only [M, LinearMap.toMatrix_apply, hb_inr, hbrepr_inl]
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      simp only [M, LinearMap.toMatrix_apply, hb_inl, hbrepr_inr, hfW, map_zero, Finsupp.zero_apply]
    · rw [Matrix.fromBlocks_apply₂₂]
      simp only [M, LinearMap.toMatrix_apply, hb_inr, hbrepr_inr]
      have hsec : (eProd.symm (f (bU j))).2 =
          eQ.symm.conj (Submodule.mapQ W W f (fun v hv ↦ hW v hv)) (bU j) := by
        apply eQ.injective
        simp only [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply,
          LinearEquiv.coe_coe, eQ.apply_symm_apply]
        have hdecomp : f (bU j) = (eProd.symm (f (bU j))).1.1 + (eProd.symm (f (bU j))).2.1 :=
          ((heProd_apply (eProd.symm (f (bU j)))).symm.trans
            (eProd.apply_symm_apply (f (bU j)))).symm
        change Submodule.Quotient.mk (eProd.symm (f (bU j))).2.1 =
          Submodule.Quotient.mk (f (bU j))
        conv_rhs => rw [hdecomp]
        rw [Submodule.Quotient.mk_add,
          (Submodule.Quotient.mk_eq_zero W).mpr (eProd.symm (f (bU j))).1.2, zero_add]
      rw [hsec]
  rw [← LinearMap.charpoly_toMatrix f b]
  change M.charpoly = _
  rw [hM_def, Matrix.charpoly_fromBlocks_zero₂₁,
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix, LinearEquiv.charpoly_conj]

private lemma charpoly_restrict_eq_of_eq [Module.Finite K V] {Φ : Module.End K V}
    {P₁ P₂ : Submodule K V} (hP : P₁ = P₂)
    (h₁ : ∀ x ∈ P₁, Φ x ∈ P₁) (h₂ : ∀ x ∈ P₂, Φ x ∈ P₂) :
    (Φ.restrict h₁).charpoly = (Φ.restrict h₂).charpoly := by
  subst hP; rfl

private lemma charpoly_restrict_chain_step [Module.Finite K V] (Φ : Module.End K V)
    (F : ℤ → Submodule K V) (hmono : ∀ {k₁ k₂ : ℤ}, k₁ ≤ k₂ → F k₁ ≤ F k₂)
    (hΦ : ∀ k : ℤ, (F k).map Φ ≤ F k) (k : ℤ) :
    (Φ.restrict (fun x hx ↦ hΦ k ⟨x, hx, rfl⟩)).charpoly =
      (Φ.restrict (fun x hx ↦ hΦ (k - 1) ⟨x, hx, rfl⟩)).charpoly *
        (Submodule.mapQ ((F (k - 1)).comap (F k).subtype) ((F (k - 1)).comap (F k).subtype)
          (Φ.restrict (fun x hx ↦ hΦ k ⟨x, hx, rfl⟩))
          (fun x hx ↦ hΦ (k - 1) ⟨x.1, hx, rfl⟩)).charpoly := by
  let Wsub := (F (k - 1)).comap (F k).subtype
  have htop : ∀ x ∈ F k, Φ x ∈ F k := fun x hx ↦ hΦ k ⟨x, hx, rfl⟩
  have hsub : ∀ x ∈ Wsub, (Φ.restrict htop) x ∈ Wsub := fun x hx ↦ hΦ (k - 1) ⟨x.1, hx, rfl⟩
  have hfac := charpoly_eq_mul_restrict_mapQ (Φ.restrict htop) Wsub hsub
  have hle : F (k - 1) ≤ F k := hmono (by omega)
  let eSub : Wsub ≃ₗ[K] F (k - 1) :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hc : eSub.conj ((Φ.restrict htop).restrict hsub) =
      Φ.restrict (fun x hx ↦ hΦ (k - 1) ⟨x, hx, rfl⟩) :=
    LinearMap.ext fun _ ↦ Subtype.ext rfl
  rw [hfac, ← LinearEquiv.charpoly_conj eSub, hc]

private lemma charpoly_restrict_monodromyFil_step [Module.Finite K V] {N Φ : Module.End K V}
    (hΦ : ∀ k : ℤ, (monodromyFil N k).map Φ ≤ monodromyFil N k) (a : ℤ) (m : ℕ) :
    (Φ.restrict (fun x hx ↦ hΦ (a + m) ⟨x, hx, rfl⟩)).charpoly =
      (Φ.restrict (fun x hx ↦ hΦ a ⟨x, hx, rfl⟩)).charpoly *
        ∏ j ∈ Finset.range m, (grFrobEnd N Φ hΦ (a + (j : ℤ) + 1)).charpoly := by
  induction m with
  | zero =>
    rw [Finset.prod_range_zero, mul_one]
    exact charpoly_restrict_eq_of_eq (congrArg (monodromyFil N) (by simp)) _ _
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
    have h1 := charpoly_restrict_eq_of_eq
      (congrArg (monodromyFil N) (show a + ((m + 1 : ℕ) : ℤ) = a + (m : ℤ) + 1 by push_cast; ring))
      (fun x hx ↦ hΦ (a + ((m + 1 : ℕ) : ℤ)) ⟨x, hx, rfl⟩)
      (fun x hx ↦ hΦ (a + (m : ℤ) + 1) ⟨x, hx, rfl⟩)
    have h2 := charpoly_restrict_chain_step Φ (monodromyFil N) (monodromyFil_mono N) hΦ
      (a + (m : ℤ) + 1)
    have h3 := charpoly_restrict_eq_of_eq
      (congrArg (monodromyFil N) (show a + (m : ℤ) + 1 - 1 = a + (m : ℤ) by ring))
      (fun x hx ↦ hΦ (a + (m : ℤ) + 1 - 1) ⟨x, hx, rfl⟩)
      (fun x hx ↦ hΦ (a + (m : ℤ)) ⟨x, hx, rfl⟩)
    rw [h1, h2, h3]; rfl

/-- Characteristic polynomial factorization along `monodromyFil N`: when `N ^ d = 0`,
`Φ.charpoly = ∏ k ∈ Icc (-d) d, (grFrobEnd N Φ hΦ k).charpoly`. -/
theorem charpoly_eq_prod_grFrobEnd [Module.Finite K V] {N Φ : Module.End K V}
    (hΦ : ∀ k : ℤ, (monodromyFil N k).map Φ ≤ monodromyFil N k) {d : ℕ} (hN : N ^ d = 0) :
    Φ.charpoly = ∏ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), (grFrobEnd N Φ hΦ k).charpoly := by
  have hrun := charpoly_restrict_monodromyFil_step hΦ (-(d : ℤ) - 1) (2 * d + 1)
  have htop_eq : monodromyFil N (-(d : ℤ) - 1 + ((2 * d + 1 : ℕ) : ℤ)) = ⊤ :=
    monodromyFil_eq_top hN (by push_cast; omega)
  have hbot_eq : monodromyFil N (-(d : ℤ) - 1) = ⊥ := monodromyFil_eq_bot hN (by omega)
  have hL : (Φ.restrict (fun x hx ↦
      hΦ (-(d : ℤ) - 1 + ((2 * d + 1 : ℕ) : ℤ)) ⟨x, hx, rfl⟩)).charpoly = Φ.charpoly := by
    let eTop : monodromyFil N (-(d : ℤ) - 1 + ((2 * d + 1 : ℕ) : ℤ)) ≃ₗ[K] V :=
      (subEqEquiv htop_eq).trans Submodule.topEquiv
    have hc : eTop.conj (Φ.restrict (fun x hx ↦
        hΦ (-(d : ℤ) - 1 + ((2 * d + 1 : ℕ) : ℤ)) ⟨x, hx, rfl⟩)) = Φ :=
      LinearMap.ext fun _ ↦ rfl
    rw [← LinearEquiv.charpoly_conj eTop, hc]
  have hBot : (Φ.restrict (fun x hx ↦ hΦ (-(d : ℤ) - 1) ⟨x, hx, rfl⟩)).charpoly = 1 := by
    have : Subsingleton (monodromyFil N (-(d : ℤ) - 1)) := by rw [hbot_eq]; infer_instance
    exact charpoly_eq_one_of_subsingleton _
  rw [hL, hBot, one_mul] at hrun
  rw [hrun]
  refine Finset.prod_bij (fun j _ ↦ -(d : ℤ) - 1 + (j : ℤ) + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
    (fun _ _ _ _ heq ↦ by omega)
    (fun k hk ↦ ⟨(k + d).toNat, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
      by rw [Int.toNat_of_nonneg (by rw [Finset.mem_Icc] at hk; omega)]; ring⟩)
    (fun _ _ ↦ rfl)

/-- **Monodromy-Weight Purity (Deligne, Weil II §1.6)**: `(Φ, N)` is monodromy-weight pure of
central weight `w_wt` along `ι : K →+* ℂ` at residue cardinality `q` if for every `k : ℤ`,
`(grFrobEnd N Φ hΦ k).charpoly.map ι` is pure of weight `w_wt + k`. -/
@[expose]
def IsMonodromyWeightPure [Module.Finite K V] (q : ℕ) (w_wt : ℝ) (ι : K →+* ℂ)
    (Φ N : Module.End K V) (hΦ : ∀ k : ℤ, (monodromyFil N k).map Φ ≤ monodromyFil N k) : Prop :=
  ∀ k : ℤ, IsPureOfWeight q (w_wt + (k : ℝ)) ((grFrobEnd N Φ hΦ k).charpoly.map ι)

theorem isMonodromyWeightPure_iff [Module.Finite K V] (q : ℕ) (w_wt : ℝ) (ι : K →+* ℂ)
    (Φ N : Module.End K V) (hΦ : ∀ k : ℤ, (monodromyFil N k).map Φ ≤ monodromyFil N k) :
    IsMonodromyWeightPure q w_wt ι Φ N hΦ ↔
      ∀ k : ℤ, IsPureOfWeight q (w_wt + (k : ℝ)) ((grFrobEnd N Φ hΦ k).charpoly.map ι) :=
  Iff.rfl

/-- For zero monodromy `N = 0`, monodromy-weight purity reduces identically to single-weight Weil
purity `IsPureOfWeight q w_wt (Φ.charpoly.map ι)`. -/
theorem isMonodromyWeightPure_iff_of_monodromy_zero [Module.Finite K V] (q : ℕ) (w_wt : ℝ)
    (ι : K →+* ℂ) (Φ : Module.End K V)
    (hΦ : ∀ k : ℤ, (monodromyFil (0 : Module.End K V) k).map Φ ≤
      monodromyFil (0 : Module.End K V) k) :
    IsMonodromyWeightPure q w_wt ι Φ 0 hΦ ↔ IsPureOfWeight q w_wt (Φ.charpoly.map ι) := by
  have hgr0 : (grFrobEnd (0 : Module.End K V) Φ hΦ 0).charpoly = Φ.charpoly := by
    have hM0 : monodromyFil (0 : Module.End K V) 0 = ⊤ := by simp [monodromyFil_zero]
    have hMm1 : monodromyFil (0 : Module.End K V) (-1) = ⊥ := by simp [monodromyFil_zero]
    let e0 : monodromyGr (0 : Module.End K V) 0 ≃ₗ[K] V :=
      (Submodule.quotEquivOfEqBot _ (by
        rw [show (0 : ℤ) - 1 = -1 by rfl, hMm1, Submodule.comap_bot, Submodule.ker_subtype])).trans
        ((subEqEquiv hM0).trans Submodule.topEquiv)
    rw [← LinearEquiv.charpoly_conj e0]; congr 1
  constructor
  · intro hpure; simpa [hgr0] using hpure 0
  · intro hpure k
    by_cases hk : k = 0
    · subst hk; simpa [hgr0] using hpure
    · have : Subsingleton (monodromyGr (0 : Module.End K V) k) := by
        by_cases hkpos : 0 < k
        · have hcomap : (monodromyFil (0 : Module.End K V) (k - 1)).comap
              (monodromyFil (0 : Module.End K V) k).subtype = ⊤ := by
            have hk1 : (0 : ℤ) ≤ k - 1 := by omega
            have htop1 : monodromyFil (0 : Module.End K V) (k - 1) = ⊤ := by
              rw [monodromyFil_zero]; simp only [hk1, ↓reduceIte]
            rw [htop1]; exact Submodule.comap_top _
          rw [monodromyGr, hcomap]; infer_instance
        · have h1 : monodromyFil (0 : Module.End K V) k = ⊥ := by
            have hnot : ¬ (0 : ℤ) ≤ k := by omega
            rw [monodromyFil_zero]; simp only [hnot, ↓reduceIte]
          have : Subsingleton (monodromyFil (0 : Module.End K V) k) := by rw [h1]; infer_instance
          infer_instance
      intro α hα
      rw [charpoly_eq_one_of_subsingleton _, Polynomial.map_one, Polynomial.IsRoot.def,
        Polynomial.eval_one] at hα
      exact absurd hα one_ne_zero

private lemma matrix_charpoly_smul {n : ℕ} (c : K) (A : Matrix (Fin n) (Fin n) K) :
    (c • A).charpoly = A.charpoly.scaleRoots c := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, Matrix.charpoly_zero]
    ext j; rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_X_pow]
    by_cases hj : j = n
    · subst hj
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]
      simpa [Fintype.card_fin] using (Matrix.charpoly_monic A).coeff_natDegree.symm
    · by_cases hlt : j < n
      · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, zero_pow (by omega), mul_zero]
        simp [hj]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega), zero_mul]
        simp [hj]
  · rw [Matrix.charpoly, Matrix.charpoly, Matrix.charmatrix, Matrix.charmatrix]
    have h1 : (Matrix.scalar (Fin n)) Polynomial.X - Polynomial.C.mapMatrix (c • A) =
        Polynomial.C c • ((Matrix.scalar (Fin n)) (Polynomial.C c⁻¹ * Polynomial.X) -
          Polynomial.C.mapMatrix A) := by
      ext r s
      by_cases hrs : r = s
      · subst hrs
        simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
          RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
          mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
      · rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hrs, Matrix.diagonal_apply_ne _ hrs,
          RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply,
          Matrix.smul_apply, smul_eq_mul, smul_eq_mul, zero_sub, zero_sub, map_mul, mul_neg]
    rw [h1, Matrix.det_smul, Fintype.card_fin]
    have hcomp : ((Matrix.scalar (Fin n)) (Polynomial.C c⁻¹ * Polynomial.X) -
        Polynomial.C.mapMatrix A).det =
        (((Matrix.scalar (Fin n)) Polynomial.X - Polynomial.C.mapMatrix A).det).comp
          (Polynomial.C c⁻¹ * Polynomial.X) := by
      have hdet := RingHom.map_det (Polynomial.compRingHom (Polynomial.C c⁻¹ * Polynomial.X))
        ((Matrix.scalar (Fin n)) Polynomial.X - Polynomial.C.mapMatrix A)
      refine Eq.trans ?_ hdet.symm
      congr 1; ext r s; by_cases hrs : r = s <;> simp [hrs]
    rw [hcomp]
    have hdeg : (((Matrix.scalar (Fin n)) Polynomial.X - Polynomial.C.mapMatrix A).det).natDegree =
        n := by
      simpa [Matrix.charpoly, Matrix.charmatrix] using Matrix.charpoly_natDegree_eq_dim A
    ext m; rw [← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_scaleRoots, hdeg]
    have hcoeff_c : ∀ p : Polynomial K,
        (p.comp (Polynomial.C c⁻¹ * Polynomial.X)).coeff m = (c⁻¹) ^ m * p.coeff m := fun p ↦ by
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_congr rfl fun a _ ↦
        (show (if m = a then p.coeff a * (c⁻¹) ^ a else 0) =
            if a = m then (c⁻¹) ^ m * p.coeff m else 0 by
          by_cases ham : a = m
          · subst ham; simp [mul_comm]
          · simp [ham, Ne.symm ham]), Finset.sum_ite_eq']
      by_cases hm : m ∈ p.support
      · simp [hm]
      · simp only [hm, ↓reduceIte, Polynomial.notMem_support_iff.mp hm, mul_zero]
    rw [hcoeff_c]
    by_cases hmn : m ≤ n
    · rw [← mul_assoc, inv_pow, ← pow_sub₀ c hc hmn]; ring
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero, zero_mul]

/-- **Hard Lefschetz Purity Symmetry**: under `Φ ∘ₗ N = (q : K)⁻¹ • (N ∘ₗ Φ)` (`q ≥ 1`), purity of
weight `w_wt + k` on `Gr_k^M` automatically implies purity of weight `w_wt - k` on `Gr_{-k}^M`. -/
theorem hardLefschetz_grFrobEnd_isPureOfWeight [Module.Finite K V] {q : ℕ} (hq : 1 ≤ q)
    (hqK : (q : K) ≠ 0) (w_wt : ℝ) (ι : K →+* ℂ) {Φ N : Module.End K V}
    (hinter : Φ ∘ₗ N = (q : K)⁻¹ • (N ∘ₗ Φ)) (hN : IsNilpotent N) (k : ℕ)
    (hpure : IsPureOfWeight q (w_wt + (k : ℝ))
      ((grFrobEnd N Φ (map_monodromyFil_le_of_intertwine (inv_ne_zero hqK) hinter)
        (k : ℤ)).charpoly.map ι)) :
    IsPureOfWeight q (w_wt + (-(k : ℤ) : ℝ))
      ((grFrobEnd N Φ (map_monodromyFil_le_of_intertwine (inv_ne_zero hqK) hinter)
        (-(k : ℤ))).charpoly.map ι) := by
  let hΦ := map_monodromyFil_le_of_intertwine (inv_ne_zero hqK) hinter
  have hint := hardLefschetzEquiv_intertwine_grFrobEnd (inv_ne_zero hqK) hinter hN k
  let e := hardLefschetzEquiv N hN k
  have hconj : grFrobEnd N Φ hΦ (-(k : ℤ)) =
      e.conj (((q : K)⁻¹ ^ k) • grFrobEnd N Φ hΦ (k : ℤ)) :=
    LinearMap.ext fun y ↦ by
      simpa [e, LinearEquiv.conj_apply] using LinearMap.congr_fun hint (e.symm y)
  have hcp : (grFrobEnd N Φ hΦ (-(k : ℤ))).charpoly =
      (grFrobEnd N Φ hΦ (k : ℤ)).charpoly.scaleRoots ((q : K)⁻¹ ^ k) := by
    rw [hconj, LinearEquiv.charpoly_conj e]
    let b := Module.finBasis K (monodromyGr N (k : ℤ))
    rw [← LinearMap.charpoly_toMatrix _ b, ← LinearMap.charpoly_toMatrix _ b, map_smul]
    exact matrix_charpoly_smul ((q : K)⁻¹ ^ k) (LinearMap.toMatrix b b (grFrobEnd N Φ hΦ (k : ℤ)))
  have hlc : ι (grFrobEnd N Φ hΦ (k : ℤ)).charpoly.leadingCoeff ≠ 0 := by
    rw [(LinearMap.charpoly_monic _).leadingCoeff, map_one]; exact one_ne_zero
  rw [hcp, Polynomial.map_scaleRoots _ _ ι hlc]
  have hnorm : ‖ι ((q : K)⁻¹ ^ k)‖ = (q : ℝ) ^ (((-2 * (k : ℝ))) / 2) := by
    rw [map_pow, map_inv₀, map_natCast, norm_pow, norm_inv, Complex.norm_natCast]
    rw [show (-2 * (k : ℝ)) / 2 = -(k : ℝ) by ring,
      Real.rpow_neg (by exact_mod_cast (Nat.zero_le q)), Real.rpow_natCast, inv_pow]
  have hsc := isPureOfWeight_scaleRoots (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
    ((LinearMap.charpoly_monic _).map ι) hpure hnorm
  have hwt : w_wt + (k : ℝ) + -2 * (k : ℝ) = w_wt + (-(k : ℤ) : ℝ) := by push_cast; ring
  rwa [hwt] at hsc

/-- **Deligne–Caraiani Purity Monodromy Vanishing**: if `Φ ∘ₗ N = (q : K)⁻¹ • (N ∘ₗ Φ)` with
`2 ≤ q`, `N` nilpotent, and `Φ.charpoly.map ι` is pure of a single weight `w_wt`, then `N = 0`. -/
theorem monodromy_eq_zero_of_isPureOfWeight_and_intertwine [Module.Finite K V] {q : ℕ}
    (hq : 2 ≤ q) (hqK : (q : K) ≠ 0) {w_wt : ℝ} (ι : K →+* ℂ) {Φ N : Module.End K V}
    (hinter : Φ ∘ₗ N = (q : K)⁻¹ • (N ∘ₗ Φ)) (hN : IsNilpotent N)
    (hpure : IsPureOfWeight q w_wt (Φ.charpoly.map ι)) : N = 0 := by
  classical
  by_contra hN0
  obtain ⟨d, hd⟩ := hN
  have hd1 : 1 ≤ d := by
    cases d with
    | zero =>
      exfalso; apply hN0; ext v
      have hv : v = 0 := by simpa using LinearMap.congr_fun hd v
      rw [hv, map_zero, LinearMap.zero_apply]
    | succ d' => omega
  let S := (Finset.range (d + 1)).filter fun m ↦ N ^ m ≠ 0
  have hS : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa⟩⟩
  let r := S.max' hS
  have hr1 : 1 ≤ r :=
    Finset.le_max' S 1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa⟩)
  have hr_ne : N ^ r ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hr_succ : N ^ (r + 1) = 0 := by
    by_contra hne
    have hlt : r + 1 ≤ d := by
      by_contra hgt
      exact hne (by rw [← Nat.add_sub_of_le (by omega : d ≤ r + 1), pow_add, hd, zero_mul])
    have := Finset.le_max' S (r + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)
    omega
  let hΦ := map_monodromyFil_le_of_intertwine (inv_ne_zero hqK) hinter
  have hfac := charpoly_eq_prod_grFrobEnd hΦ hr_succ
  have hgr_nontriv : Nontrivial (monodromyGr N (-(r : ℤ))) := by
    obtain ⟨v, hv⟩ : ∃ v : V, (N ^ r) v ≠ 0 := by
      by_contra hall; push Not at hall; exact hr_ne (LinearMap.ext hall)
    refine ⟨⟨Submodule.Quotient.mk ⟨(N ^ r) v, by
      rw [monodromyFil_neg_eq_range hr_succ]; exact ⟨v, rfl⟩⟩, 0, fun h0 ↦ ?_⟩⟩
    rw [Submodule.Quotient.mk_eq_zero] at h0
    change (N ^ r) v ∈ monodromyFil N (-(r : ℤ) - 1) at h0
    rw [monodromyFil_eq_bot hr_succ (by omega), Submodule.mem_bot] at h0
    exact hv h0
  have hpure_r : IsPureOfWeight q w_wt ((grFrobEnd N Φ hΦ (r : ℤ)).charpoly.map ι) :=
    fun z hz ↦ hpure z (by
      rw [hfac, Polynomial.map_prod, Polynomial.IsRoot.def, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (i := (r : ℤ))
        (Finset.mem_Icc.mpr ⟨by push_cast; omega, by push_cast; omega⟩) hz)
  have hpure_neg := hardLefschetz_grFrobEnd_isPureOfWeight (by omega) hqK (w_wt - (r : ℝ)) ι hinter
    ⟨r + 1, hr_succ⟩ r (by simpa [sub_add_cancel] using hpure_r)
  have hdeg_neg : 1 ≤ ((grFrobEnd N Φ hΦ (-(r : ℤ))).charpoly.map ι).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective ι.injective, charpoly_natDegree_eq_finrank]
    exact Module.finrank_pos (R := K) (M := monodromyGr N (-(r : ℤ)))
  have hpos_deg : 0 < ((grFrobEnd N Φ hΦ (-(r : ℤ))).charpoly.map ι).degree := by
    rw [Polynomial.degree_eq_natDegree ((LinearMap.charpoly_monic _).map ι).ne_zero]
    exact_mod_cast (by omega : 0 < _)
  obtain ⟨β, hβ⟩ := Complex.exists_root hpos_deg
  have hβ_Φ : (Φ.charpoly.map ι).IsRoot β := by
    rw [hfac, Polynomial.map_prod, Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (i := -(r : ℤ))
      (Finset.mem_Icc.mpr ⟨by push_cast; omega, by push_cast; omega⟩) hβ
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hexp_eq : w_wt / 2 = (w_wt - (r : ℝ) + (-(r : ℤ) : ℝ)) / 2 :=
    (Real.strictMono_rpow_of_base_gt_one hq1).injective
      ((hpure β hβ_Φ).symm.trans (hpure_neg β hβ))
  have hr0 : (r : ℝ) = 0 := by push_cast at hexp_eq; linarith
  exact (by omega : r ≠ 0) (Nat.cast_eq_zero.mp hr0)

/-- **Frobenius Weight Interval under Monodromy-Weight Purity**: if `(Φ, N)` is monodromy-weight
pure of central weight `w_wt` with `N ^ d = 0` (`1 ≤ d`, `1 ≤ q`), every complex root `α` of
`Φ.charpoly.map ι` lies in the weight interval `[w_wt - (d - 1), w_wt + (d - 1)]`. -/
theorem frobWeight_bounds_of_isMonodromyWeightPure [Module.Finite K V] {q d : ℕ} (hq : 1 ≤ q)
    (hd : 1 ≤ d) {w_wt : ℝ} (ι : K →+* ℂ) {Φ N : Module.End K V}
    (hΦ : ∀ k : ℤ, (monodromyFil N k).map Φ ≤ monodromyFil N k) (hN : N ^ d = 0)
    (hpure : IsMonodromyWeightPure q w_wt ι Φ N hΦ) :
    ∀ α : ℂ, (Φ.charpoly.map ι).IsRoot α →
      (q : ℝ) ^ ((w_wt - ((d - 1 : ℕ) : ℝ)) / 2) ≤ ‖α‖ ∧
      ‖α‖ ≤ (q : ℝ) ^ ((w_wt + ((d - 1 : ℕ) : ℝ)) / 2) := by
  intro α hα
  rw [charpoly_eq_prod_grFrobEnd hΦ hN, Polynomial.map_prod, Polynomial.IsRoot.def,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hα
  rcases hα with ⟨k, _, hαk⟩
  have hnorm : ‖α‖ = (q : ℝ) ^ ((w_wt + (k : ℝ)) / 2) := hpure k α hαk
  have hkd : -((d - 1 : ℕ) : ℤ) ≤ k ∧ k ≤ ((d - 1 : ℕ) : ℤ) := by
    have hk_ne : Nontrivial (monodromyGr N k) := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      rw [charpoly_eq_one_of_subsingleton _, Polynomial.map_one, Polynomial.eval_one] at hαk
      exact one_ne_zero hαk
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have : Subsingleton (monodromyFil N k) := by
        rw [monodromyFil_eq_bot hN (by omega)]; infer_instance
      exact not_subsingleton (monodromyGr N k) inferInstance
    · by_contra hgt
      have htop1 : monodromyFil N (k - 1) = ⊤ := monodromyFil_eq_top hN (by omega)
      have hcomap : (monodromyFil N (k - 1)).comap (monodromyFil N k).subtype = ⊤ := by
        rw [htop1]; exact Submodule.comap_top _
      have : Subsingleton (monodromyGr N k) := by rw [monodromyGr, hcomap]; infer_instance
      exact not_subsingleton (monodromyGr N k) inferInstance
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [hnorm]
  refine ⟨Real.rpow_le_rpow_of_exponent_le hq1 ?_, Real.rpow_le_rpow_of_exponent_le hq1 ?_⟩
  · have : -(((d - 1 : ℕ) : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hkd.1
    linarith
  · have : (k : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hkd.2
    linarith

/-- **Tate-Twist Compatibility of Monodromy-Weight Purity**: scaling `Φ ↦ (q : K) ^ m • Φ`
shifts central weight `w_wt ↦ w_wt + 2 * m`. -/
theorem isMonodromyWeightPure_smul_qpow [Module.Finite K V] {q : ℕ} (hq : 1 ≤ q)
    {w_wt : ℝ} (ι : K →+* ℂ) {Φ N : Module.End K V}
    (hΦ : ∀ k : ℤ, (monodromyFil N k).map Φ ≤ monodromyFil N k) (m : ℕ)
    (hpure : IsMonodromyWeightPure q w_wt ι Φ N hΦ) :
    let hΦ' : ∀ k : ℤ, (monodromyFil N k).map ((q : K) ^ m • Φ) ≤ monodromyFil N k :=
      fun k _ ⟨v, hv, hveq⟩ ↦ by
        rw [← hveq, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ (hΦ k ⟨v, hv, rfl⟩)
    IsMonodromyWeightPure q (w_wt + 2 * (m : ℝ)) ι ((q : K) ^ m • Φ) N hΦ' := by
  intro hΦ' k
  have hgr : grFrobEnd N ((q : K) ^ m • Φ) hΦ' k = (q : K) ^ m • grFrobEnd N Φ hΦ k :=
    LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun _ ↦ rfl
  rw [hgr]
  have hcp_smul : ((q : K) ^ m • grFrobEnd N Φ hΦ k).charpoly =
      (grFrobEnd N Φ hΦ k).charpoly.scaleRoots ((q : K) ^ m) := by
    let b := Module.finBasis K (monodromyGr N k)
    rw [← LinearMap.charpoly_toMatrix _ b, ← LinearMap.charpoly_toMatrix _ b, map_smul]
    exact matrix_charpoly_smul ((q : K) ^ m) (LinearMap.toMatrix b b (grFrobEnd N Φ hΦ k))
  have hlc : ι (grFrobEnd N Φ hΦ k).charpoly.leadingCoeff ≠ 0 := by
    rw [(LinearMap.charpoly_monic _).leadingCoeff, map_one]; exact one_ne_zero
  rw [hcp_smul, Polynomial.map_scaleRoots _ _ ι hlc]
  have hnorm : ‖ι ((q : K) ^ m)‖ = (q : ℝ) ^ ((2 * (m : ℝ)) / 2) := by
    rw [map_pow, map_natCast, norm_pow, Complex.norm_natCast,
      show (2 * (m : ℝ)) / 2 = (m : ℝ) by ring, Real.rpow_natCast]
  have hsc := isPureOfWeight_scaleRoots (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
    ((LinearMap.charpoly_monic _).map ι) (hpure k) hnorm
  simpa [show w_wt + (k : ℝ) + 2 * (m : ℝ) = w_wt + 2 * (m : ℝ) + (k : ℝ) by ring] using hsc

/-- **Equivalence Invariance of Monodromy-Weight Purity**: conjugating `(Φ, N)` by any linear
equivalence `e : V ≃ₗ[K] W` preserves `IsMonodromyWeightPure`. -/
theorem isMonodromyWeightPure_conj [Module.Finite K V] {W : Type*} [AddCommGroup W] [Module K W]
    [Module.Finite K W] {q : ℕ} {w_wt : ℝ} (ι : K →+* ℂ)
    {Φ₁ N₁ : Module.End K V} {Φ₂ N₂ : Module.End K W}
    (hΦ₁ : ∀ k : ℤ, (monodromyFil N₁ k).map Φ₁ ≤ monodromyFil N₁ k)
    (hΦ₂ : ∀ k : ℤ, (monodromyFil N₂ k).map Φ₂ ≤ monodromyFil N₂ k)
    (e : V ≃ₗ[K] W) (hN : e.toLinearMap ∘ₗ N₁ = N₂ ∘ₗ e.toLinearMap)
    (hΦ : e.toLinearMap ∘ₗ Φ₁ = Φ₂ ∘ₗ e.toLinearMap) :
    IsMonodromyWeightPure q w_wt ι Φ₁ N₁ hΦ₁ ↔ IsMonodromyWeightPure q w_wt ι Φ₂ N₂ hΦ₂ := by
  have hcp_eq : ∀ k : ℤ, (grFrobEnd N₁ Φ₁ hΦ₁ k).charpoly = (grFrobEnd N₂ Φ₂ hΦ₂ k).charpoly := by
    intro k
    have hM := map_monodromyFil_eq_of_equiv e hN k
    have hMp := map_monodromyFil_eq_of_equiv e hN (k - 1)
    let eFil : monodromyFil N₁ k ≃ₗ[K] monodromyFil N₂ k :=
      { toFun := fun x ↦ ⟨e x.1, hM ▸ ⟨x.1, x.2, rfl⟩⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
          rw [← hM] at hw; rcases hw with ⟨v, hv, hveq⟩; simpa [← hveq] using hv⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    let eGr : monodromyGr N₁ k ≃ₗ[K] monodromyGr N₂ k :=
      quotEquivOfEquiv eFil (by
        ext ⟨w, hw⟩
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
        constructor
        · rintro ⟨⟨v, _⟩, hvp, hveq⟩
          have hev : e v = w := congrArg Subtype.val hveq
          rw [← hev, ← hMp]; exact ⟨v, hvp, rfl⟩
        · intro hwp; rw [← hMp] at hwp; rcases hwp with ⟨v, hvp, hveq⟩
          exact ⟨⟨v, monodromyFil_mono N₁ (by omega) hvp⟩, hvp, Subtype.ext hveq⟩)
    rw [← LinearEquiv.charpoly_conj eGr]; congr 1
    refine LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun ⟨w, hw⟩ ↦ ?_
    have hv : e.symm w ∈ monodromyFil N₁ k := by
      rw [← hM] at hw; rcases hw with ⟨v, hv, rfl⟩; simpa using hv
    have hsym : eGr.symm (Submodule.Quotient.mk ⟨w, hw⟩) =
        Submodule.Quotient.mk ⟨e.symm w, hv⟩ := by
      have heq : eGr (Submodule.Quotient.mk ⟨e.symm w, hv⟩) = Submodule.Quotient.mk ⟨w, hw⟩ :=
        congrArg Submodule.Quotient.mk (Subtype.ext (e.apply_symm_apply w))
      rw [← heq, eGr.symm_apply_apply]
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      hsym, grFrobEnd_mk]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    simpa [eGr, eFil] using LinearMap.congr_fun hΦ (e.symm w)
  constructor <;> intro hp k <;> [rw [← hcp_eq k]; rw [hcp_eq k]] <;> exact hp k

/-- If `Φ` stabilizes every step of `monodromyFil N`, then so does `Φ ^ m` for every `m : ℕ`. -/
theorem map_monodromyFil_pow_le {N Φ : Module.End K V}
    (hΦ : ∀ k : ℤ, (monodromyFil N k).map Φ ≤ monodromyFil N k) (m : ℕ) (k : ℤ) :
    (monodromyFil N k).map (Φ ^ m) ≤ monodromyFil N k := by
  induction m with
  | zero =>
    rw [pow_zero]; rintro _ ⟨v, hv, rfl⟩; exact hv
  | succ m ihm =>
    calc (monodromyFil N k).map (Φ ^ (m + 1)) = ((monodromyFil N k).map (Φ ^ m)).map Φ := by
          rw [pow_succ', ← Submodule.map_comp]; rfl
      _ ≤ (monodromyFil N k).map Φ := Submodule.map_mono ihm
      _ ≤ monodromyFil N k := hΦ k

/-- **Base-Change Compatibility of Monodromy-Weight Purity**: replacing `Φ ↦ Φ ^ f` (`f ≥ 1`)
preserves monodromy-weight purity of central weight `w_wt` relative to `q ^ f`. -/
theorem isMonodromyWeightPure_pow [Module.Finite K V] {q f : ℕ} (hf : 1 ≤ f)
    {w_wt : ℝ} (ι : K →+* ℂ) {Φ N : Module.End K V}
    (hΦ : ∀ k : ℤ, (monodromyFil N k).map Φ ≤ monodromyFil N k)
    (hpure : IsMonodromyWeightPure q w_wt ι Φ N hΦ) :
    IsMonodromyWeightPure (q ^ f) w_wt ι (Φ ^ f) N (map_monodromyFil_pow_le hΦ f) := by
  intro k α hα
  have hgr_pow : ∀ m : ℕ, grFrobEnd N (Φ ^ m) (map_monodromyFil_pow_le hΦ m) k =
      (grFrobEnd N Φ hΦ k) ^ m := fun m ↦ by
    induction m with
    | zero => exact LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun _ ↦ rfl
    | succ m ihm =>
      refine LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun x ↦ ?_
      rw [grFrobEnd_mk, pow_succ' (grFrobEnd N Φ hΦ k), mul_apply_eq_comp, ← ihm, grFrobEnd_mk,
        grFrobEnd_mk]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      change (Φ ^ (m + 1)) x.1 = Φ ((Φ ^ m) x.1)
      rw [pow_succ', mul_apply_eq_comp]
  rw [hgr_pow f] at hα
  let b := Module.finBasis K (monodromyGr N k)
  let A := LinearMap.toMatrix b b (grFrobEnd N Φ hΦ k)
  have hpowA : ((grFrobEnd N Φ hΦ k) ^ f).charpoly.map ι = ((A.map ι) ^ f).charpoly := by
    have h1 : ∀ m : ℕ, LinearMap.toMatrix b b ((grFrobEnd N Φ hΦ k) ^ m) = A ^ m := fun m ↦ by
      induction m with
      | zero => simp [LinearMap.toMatrix_one]
      | succ m ih => rw [pow_succ, pow_succ, LinearMap.toMatrix_mul, ih]
    have hmap_pow : ∀ m : ℕ, (A ^ m).map ι = (A.map ι) ^ m := fun m ↦ by
      induction m with
      | zero => simp [Matrix.map_one]
      | succ m ih => rw [pow_succ, pow_succ, Matrix.map_mul, ih]
    rw [← LinearMap.charpoly_toMatrix _ b, h1 f, ← Matrix.charpoly_map, hmap_pow f]
  rw [hpowA] at hα
  have hex : ∃ ζ : ℂ, (A.map ι).charpoly.IsRoot ζ ∧ ζ ^ f = α := by
    rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly,
      Module.End.HasEigenvalue, Module.End.HasUnifEigenvalue, Module.End.genEigenspace_one,
      Submodule.ne_bot_iff] at hα
    rcases hα with ⟨v, hv, hv0⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.smul_apply,
      one_apply_eq_self, sub_eq_zero] at hv
    let P : Polynomial ℂ := Polynomial.X ^ f - Polynomial.C α
    have hP_mon : P.Monic := Polynomial.monic_X_pow_sub_C α (by omega)
    have hsplit : P = (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
      simpa [hP_mon.leadingCoeff] using
        (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
          (IsAlgClosed.card_roots_eq_natDegree (p := P))).symm
    have htoLin_pow : ∀ m : ℕ,
        Matrix.toLin' ((A.map ι) ^ m) = Matrix.toLin' (A.map ι) ^ m := fun m ↦ by
      induction m with
      | zero => simp [Matrix.toLin'_one]; rfl
      | succ m ih => rw [pow_succ, pow_succ, Matrix.toLin'_mul, ih]; rfl
    have haeval : Polynomial.aeval (Matrix.toLin' (A.map ι)) P v = 0 := by
      simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
        ← htoLin_pow, Matrix.toLin'_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        one_apply_eq_self, hv, sub_self]
    rw [hsplit] at haeval
    obtain ⟨L, hL⟩ := Quotient.exists_rep P.roots
    rw [← hL, Multiset.quot_mk_to_coe, Multiset.map_coe, Multiset.prod_coe] at haeval
    have hlist : ∀ (L : List ℂ) (v : Fin (Module.finrank K (monodromyGr N k)) → ℂ), v ≠ 0 →
        Polynomial.aeval (Matrix.toLin' (A.map ι))
          (L.map fun r ↦ Polynomial.X - Polynomial.C r).prod v = 0 →
        ∃ r ∈ L, ∃ w, w ≠ 0 ∧ Matrix.toLin' (A.map ι) w = r • w := by
      intro L
      induction L with
      | nil =>
        intro v hv0' hz
        simp only [List.map_nil, List.prod_nil, map_one, one_apply_eq_self] at hz
        exact absurd hz hv0'
      | cons a t iht =>
        intro v hv0' hz
        simp only [List.map_cons, List.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C, mul_apply_eq_comp] at hz
        set u := Polynomial.aeval (Matrix.toLin' (A.map ι))
          (t.map fun r ↦ Polynomial.X - Polynomial.C r).prod v
        by_cases hu : u = 0
        · obtain ⟨r, hr, w, hw0, hfw⟩ := iht v hv0' hu
          exact ⟨r, List.mem_cons_of_mem a hr, w, hw0, hfw⟩
        · exact ⟨a, List.mem_cons_self, u, hu,
            sub_eq_zero.mp (by simpa [Algebra.algebraMap_eq_smul_one] using hz)⟩
    obtain ⟨ζ, hζL, w, hw0, hAw⟩ := hlist L v hv0 haeval
    have hζ_root : P.IsRoot ζ :=
      (Polynomial.mem_roots hP_mon.ne_zero).mp (by rw [← hL]; exact Multiset.mem_coe.mpr hζL)
    refine ⟨ζ, ?_, sub_eq_zero.mp (by simpa [P, Polynomial.IsRoot.def] using hζ_root)⟩
    rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly,
      Module.End.HasEigenvalue, Module.End.HasUnifEigenvalue, Module.End.genEigenspace_one,
      Submodule.ne_bot_iff]
    exact ⟨w, by rw [LinearMap.mem_ker, LinearMap.sub_apply, hAw, LinearMap.smul_apply,
      one_apply_eq_self, sub_self], hw0⟩
  rcases hex with ⟨ζ, hζ, rfl⟩
  have hζ_norm : ‖ζ‖ = (q : ℝ) ^ ((w_wt + (k : ℝ)) / 2) :=
    hpure k ζ (by rwa [← LinearMap.charpoly_toMatrix _ b, ← Matrix.charpoly_map])
  rw [norm_pow, hζ_norm, Nat.cast_pow,
    ← Real.rpow_natCast ((q : ℝ) ^ ((w_wt + (k : ℝ)) / 2)) f,
    ← Real.rpow_mul (Nat.cast_nonneg q), ← Real.rpow_natCast (q : ℝ) f,
    ← Real.rpow_mul (Nat.cast_nonneg q)]
  congr 1; ring

end MonodromyPurity

end PaperLib.MonodromyWeightFiltration
