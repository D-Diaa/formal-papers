module

public import PaperLib.Algebra.OreExtension.SkewPBW
public import PaperLib.Algebra.OreExtension.SkewPolynomial.Noetherian

import Mathlib.Data.Nat.Pairing

/-!
# Quasi-Commutative Skew PBW Extensions and Iterated Ore Embeddings

This module proves the Lezama–Reyes embedding theorem showing that every quasi-commutative
skew PBW extension over a Dedekind-finite base ring (or with unit upper-triangular
commutation scalars `d_{i,j}`) is an iterated injective Ore extension of endomorphism type,
together with Ore-extension and non-Dedekind-finite sharpness witnesses.

## Main declarations

- `SkewPBW.IsSkewPBWExtension.IsQuasiCommutative.isIteratedInjOreExtension_of_isUnit`
- `SkewPBW.IsSkewPBWExtension.IsQuasiCommutative.isIteratedInjOreExtension`
- `SkewPBW.oreExtension_isSkewPBWExtension`
- `SkewPBW.exists_isQuasiCommutative_not_isUnit`
-/

public section

namespace SkewPBW

namespace IsSkewPBWExtension

private lemma finsupp_split_min {A : Type*} [Monoid A] {n : ℕ} (x : Fin n → A)
    {α : Fin n →₀ ℕ} (hα : α ≠ 0) :
    let i₀ := α.support.min' (Finsupp.support_nonempty_iff.mpr hα)
    let α' := α - Finsupp.single i₀ 1
    α i₀ ≠ 0 ∧ Finsupp.single i₀ 1 + α' = α ∧ α'.degree + 1 = α.degree ∧
      (∀ m : Fin n, α' m ≠ 0 → i₀ ≤ m) ∧ monomial x α = x i₀ * monomial x α' := by
  have hne := Finsupp.support_nonempty_iff.mpr hα
  let i₀ := α.support.min' hne; let α' := α - Finsupp.single i₀ 1
  have hi₀ : α i₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne)
  have hα_eq : Finsupp.single i₀ 1 + α' = α := by
    ext m; by_cases hm : m = i₀ <;> simp [α', hm]; omega
  have hdeg : α'.degree + 1 = α.degree := by
    have hs : (Finsupp.single i₀ 1).degree + α'.degree = α.degree := by rw [← map_add, hα_eq]
    simp only [Finsupp.degree_single] at hs; omega
  have hle : ∀ m : Fin n, α' m ≠ 0 → i₀ ≤ m := fun m hm ↦ by_contra fun hlt ↦
    hlt (Finset.min'_le _ m (Finsupp.mem_support_iff.mpr fun h0 ↦ by simp [α', h0] at hm))
  exact ⟨hi₀, hα_eq, hdeg, hle,
    by conv_lhs => rw [← hα_eq]; exact (mul_monomial_of_le x hle).symm⟩


private lemma finsupp_finset_sum_apply {α β κ : Type*} [AddCommMonoid β] (s : Finset κ)
    (f : κ → α →₀ β) (a : α) : (∑ k ∈ s, f k) a = ∑ k ∈ s, f k a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Finsupp.add_apply, ih]

section LezamaReyes

universe u v w
open TauCeti (OreExtension)
open TauCeti.OreExtension

private lemma finsupp_exists_mem_support_of_sum {α β κ : Type*} [AddCommMonoid β]
    {s : Finset κ} {f : κ → α →₀ β} {a : α} (ha : a ∈ (∑ k ∈ s, f k).support) :
    ∃ k ∈ s, a ∈ (f k).support := by
  have hne : ∑ k ∈ s, f k a ≠ 0 := by
    rw [← finsupp_finset_sum_apply]; exact Finsupp.mem_support_iff.mp ha
  obtain ⟨k, hk, hka⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨k, hk, Finsupp.mem_support_iff.mpr hka⟩

section LezamaReyesAux

variable {k : Type w} {R : Type u} {A : Type v} [CommSemiring k] [Ring R] [Algebra k R]
  [Ring A] [Algebra k A] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}

private lemma quasiComm_var_mul_monomial (h : IsSkewPBWExtension ι.toRingHom n x)
    (hq : h.IsQuasiCommutative) (j : Fin n) (α : Fin n →₀ ℕ) :
    ∃ c : R, ((∀ a b : Fin n, a < b → IsUnit (h.mulVarCoeff a b)) → IsUnit c) ∧
      x j * monomial x α = ι.toRingHom c * monomial x (α + Finsupp.single j 1) := by
  classical
  have hm : ∀ (N : ℕ) (α : Fin n →₀ ℕ), (∑ i ∈ Finset.univ.filter (· < j), α i) = N →
      ∃ c : R, ((∀ a b : Fin n, a < b → IsUnit (h.mulVarCoeff a b)) → IsUnit c) ∧
        x j * monomial x α = ι.toRingHom c * monomial x (α + Finsupp.single j 1) := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro α hN; let S := Finset.univ.filter (fun i : Fin n ↦ i < j ∧ α i ≠ 0)
      by_cases hS : S.Nonempty
      · let i₀ := S.min' hS; let α' := α - Finsupp.single i₀ 1
        have hi₀_lt : i₀ < j := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2.1
        have hi₀_ne : α i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2.2
        have hα_eq : Finsupp.single i₀ 1 + α' = α := by
          ext i; by_cases hi : i = i₀ <;> simp [α', hi]; omega
        have hi₀_le : ∀ i : Fin n, α' i ≠ 0 → i₀ ≤ i := fun i hi ↦ by_contra fun hlt ↦
          hlt (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (lt_of_not_ge hlt).trans hi₀_lt, fun h0 ↦ by simp [α', h0] at hi⟩))
        obtain ⟨c', hc'u, hc'e⟩ := ih (∑ i ∈ Finset.univ.filter (· < j), α' i) (by
          rw [← hN]; exact Finset.sum_lt_sum (fun i _ ↦ Nat.sub_le _ _) ⟨i₀,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_lt⟩, by simp [α']; omega⟩) α' rfl
        have hi₀_add (i : Fin n) (hi : (α' + Finsupp.single j 1 : Fin n →₀ ℕ) i ≠ 0) : i₀ ≤ i :=
          by rw [Finsupp.add_apply] at hi; rcases eq_or_ne i j with rfl | hij
             · exact hi₀_lt.le
             · simp only [Finsupp.single_eq_of_ne hij, add_zero] at hi; exact hi₀_le i hi
        refine ⟨h.mulVarCoeff i₀ j * h.sigma i₀ c',
          fun hu ↦ (hu i₀ j hi₀_lt).mul ((hc'u hu).map (h.sigma i₀)), ?_⟩
        calc x j * monomial x α
            = (x j * x i₀) * monomial x α' := by
                conv_lhs => rw [← hα_eq, ← mul_monomial_of_le x hi₀_le]
                rw [mul_assoc]
          _ = ι.toRingHom (h.mulVarCoeff i₀ j) * (x i₀ * (x j * monomial x α')) := by
                rw [hq.mul_var_eq i₀ j]; simp only [mul_assoc]
          _ = ι.toRingHom (h.mulVarCoeff i₀ j * h.sigma i₀ c') *
                (x i₀ * monomial x (α' + Finsupp.single j 1)) := by
                rw [hc'e, ← mul_assoc, ← mul_assoc]; nth_rw 2 [mul_assoc]
                rw [(h.isEndomorphismType_iff).mp (h.isQuasiCommutative_def ▸ hq).1 i₀ c',
                  ← mul_assoc, map_mul, mul_assoc]
          _ = ι.toRingHom (h.mulVarCoeff i₀ j * h.sigma i₀ c') *
                monomial x (α + Finsupp.single j 1) := by
                rw [mul_monomial_of_le x hi₀_add, ← add_assoc, hα_eq]
      · refine ⟨1, fun _ ↦ isUnit_one, ?_⟩
        rw [map_one, one_mul, mul_monomial_of_le x (fun i hi ↦ by_contra fun hlt ↦
          hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt, hi⟩⟩), add_comm]
  exact hm _ α rfl

private def quasiSubalgebra (h : IsSkewPBWExtension ι.toRingHom n x)
    (hq : h.IsQuasiCommutative) (m : ℕ) : Subalgebra k A where
  carrier := {a : A | ∀ α ∈ (h.coords a).support, ∀ i : Fin n, m ≤ i.1 → α i = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb α hα i hi := by
    classical
    rw [h.coords_add] at hα
    rcases Finset.mem_union.mp (Finsupp.support_add hα) with ha' | hb'
    · exact ha α ha' i hi
    · exact hb α hb' i hi
  algebraMap_mem' t α hα i _ := by
    rw [← ι.commutes t, show ι (algebraMap k R t) = ι.toRingHom (algebraMap k R t) from rfl,
      h.coords_ι] at hα
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hα); rfl
  mul_mem' {a b} ha hb := by
    classical
    have hv : ∀ {j : Fin n}, j.1 < m → ∀ {u : A},
        (∀ α ∈ (h.coords u).support, ∀ i : Fin n, m ≤ i.1 → α i = 0) →
        ∀ γ ∈ (h.coords (x j * u)).support, ∀ i : Fin n, m ≤ i.1 → γ i = 0 := by
      intro j hj u hu γ hγ i hi
      have hueq : x j * u = (h.coords u).sum fun α r ↦ x j * (ι.toRingHom r * monomial x α) := by
        conv_lhs => rw [h.coords_spec u, Finsupp.mul_sum]
      rw [hueq, Finsupp.sum, h.coords_finset_sum] at hγ
      obtain ⟨α, hα, hγα⟩ := finsupp_exists_mem_support_of_sum hγ
      obtain ⟨c, _, hce⟩ := quasiComm_var_mul_monomial h hq j α
      rw [show x j * (ι.toRingHom (h.coords u α) * monomial x α) =
          ι.toRingHom (h.sigma j (h.coords u α) * c) * monomial x (α + Finsupp.single j 1) by
        rw [← mul_assoc,
          (h.isEndomorphismType_iff).mp (h.isQuasiCommutative_def ▸ hq).1 j _,
          mul_assoc, hce, ← mul_assoc, ← map_mul], h.coords_ι_mul_monomial] at hγα
      obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hγα)
      simp [hu α hα i hi, Fin.ne_of_lt (Nat.lt_of_lt_of_le hj hi)]
    have hm : ∀ (d : ℕ) (α : Fin n →₀ ℕ), α.degree = d → (∀ i : Fin n, m ≤ i.1 → α i = 0) →
        ∀ γ ∈ (h.coords (monomial x α * b)).support, ∀ i : Fin n, m ≤ i.1 → γ i = 0 := by
      intro d; induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro α _ hαs; by_cases hα0 : α = 0
        · subst hα0; simpa using hb
        · obtain ⟨hi₀, _, _, _, hmon⟩ := finsupp_split_min x hα0
          set i₀ := α.support.min' (Finsupp.support_nonempty_iff.mpr hα0)
          set α' := α - Finsupp.single i₀ 1; rw [hmon, mul_assoc]
          exact hv (by_contra fun hm ↦ hi₀ (hαs i₀ (not_lt.mp hm)))
            (ih _ (by omega) α' rfl fun i hi ↦ by simp [α', hαs i hi])
    have hasum : a * b = (h.coords a).sum fun α r ↦ ι.toRingHom r * (monomial x α * b) := by
      conv_lhs => rw [h.coords_spec a, Finsupp.sum_mul]
      exact Finsupp.sum_congr fun _ _ ↦ mul_assoc ..
    intro γ hγ i hi; rw [hasum, Finsupp.sum, h.coords_finset_sum] at hγ
    obtain ⟨α, hα, hγα⟩ := finsupp_exists_mem_support_of_sum hγ; rw [h.coords_ι_mul] at hγα
    exact hm α.degree α rfl (ha α hα) γ (Finsupp.support_smul hγα) i hi

private noncomputable def quasiSubalgebraZeroEquiv (h : IsSkewPBWExtension ι.toRingHom n x)
    (hq : h.IsQuasiCommutative) : R ≃ₐ[k] quasiSubalgebra h hq 0 :=
  AlgEquiv.ofBijective
    { toRingHom := ι.toRingHom.codRestrict _ fun r α hα _ _ ↦ by
        rw [h.coords_ι] at hα
        obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hα); rfl
      commutes' := fun t ↦ Subtype.ext (ι.commutes t) }
    ⟨fun _ _ hr ↦ h.injective (congrArg Subtype.val hr), fun ⟨a, ha⟩ ↦ by
      refine ⟨h.coords a 0, Subtype.ext ?_⟩
      have hs : (h.coords a).support ⊆ {0} := fun α hα ↦ Finset.mem_singleton.mpr <|
        Finsupp.ext fun i ↦ ha α hα i (Nat.zero_le _)
      have hae := h.coords_spec a
      rw [Finsupp.sum, Finset.sum_subset hs fun α _ hna ↦ by
        rw [Finsupp.notMem_support_iff.mp hna, map_zero, zero_mul]] at hae
      simpa using hae.symm⟩

private lemma quasiSubalgebra_step (h : IsSkewPBWExtension ι.toRingHom n x)
    (hq : h.IsQuasiCommutative) (hu : ∀ a b : Fin n, a < b → IsUnit (h.mulVarCoeff a b))
    {m : ℕ} (hm : m < n) :
    ∃ (θ : quasiSubalgebra h hq m →ₐ[k] quasiSubalgebra h hq m), Function.Injective θ ∧
      Nonempty (OreExtension θ 0 ≃ₐ[k] quasiSubalgebra h hq (m + 1)) := by
  classical
  let j : Fin n := ⟨m, hm⟩; let S := quasiSubalgebra h hq m
  let c : (Fin n →₀ ℕ) → R := fun α ↦ Classical.choose (quasiComm_var_mul_monomial h hq j α)
  have hcu (α) : IsUnit (c α) := (Classical.choose_spec (quasiComm_var_mul_monomial h hq j α)).1 hu
  have hce (α) : x j * monomial x α =
      ι.toRingHom (c α) * monomial x (α + Finsupp.single j 1) :=
    (Classical.choose_spec (quasiComm_var_mul_monomial h hq j α)).2
  have hpow {u : A} (hu : u ∈ S) (d : ℕ) :
      h.coords (u * x j ^ d) = Finsupp.mapDomain (· + Finsupp.single j d) (h.coords u) := by
    symm; refine h.coords_unique ?_
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])]
    conv_lhs => rw [h.coords_spec u, Finsupp.sum_mul]
    exact Finsupp.sum_congr fun α hα ↦ by
      rw [mul_assoc, monomial_add_single_of_le x (fun i hi ↦ by_contra fun hlt ↦
        hi (hu α hα i (le_of_lt (lt_of_not_ge hlt)))) d]
  have hrc {u v : A} (hu : u ∈ S) (hv : v ∈ S) (huv : u * x j = v * x j) : u = v := by
    have huv_mem : u - v ∈ S := fun α hα i hi ↦ by
      rw [h.coords_sub] at hα
      rcases Finset.mem_union.mp (Finsupp.support_sub hα) with ha | hb
      · exact hu α ha i hi
      · exact hv α hb i hi
    have h0 : Finsupp.mapDomain (· + Finsupp.single j 1) (h.coords (u - v)) = 0 := by
      rw [← hpow huv_mem 1, pow_one, sub_mul, huv, sub_self, h.coords_zero]
    rw [← sub_eq_zero, ← h.coords_eq_iff, h.coords_zero]
    exact Finsupp.mapDomain_injective (add_left_injective _) (by simpa using h0)
  let tval : A → A := fun u ↦
    (h.coords u).sum fun α r ↦ ι.toRingHom (h.sigma j r * c α) * monomial x α
  have htmem {u : A} (hu : u ∈ S) : tval u ∈ S := fun γ hγ i hi ↦ by
    dsimp only [tval] at hγ; rw [Finsupp.sum, h.coords_finset_sum] at hγ
    obtain ⟨α, hα, hγα⟩ := finsupp_exists_mem_support_of_sum hγ; rw [h.coords_ι_mul_monomial] at hγα
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hγα); exact hu γ hα i hi
  have htcomm {u : A} (hu : u ∈ S) : x j * u = tval u * x j := by
    conv_lhs => rw [h.coords_spec u, Finsupp.mul_sum]
    dsimp only [tval]; rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [← mul_assoc, (h.isEndomorphismType_iff).mp (h.isQuasiCommutative_def ▸ hq).1 j _,
      mul_assoc, hce α, ← mul_assoc, ← map_mul, mul_assoc, monomial_add_single_of_le x
        (fun i hi ↦ by_contra fun hlt ↦ hi (hu α hα i (le_of_lt (lt_of_not_ge hlt)))) 1, pow_one]
  let θ : S →ₐ[k] S :=
    { toFun := fun u ↦ ⟨tval u.1, htmem u.2⟩
      map_one' := Subtype.ext <| hrc (htmem S.one_mem) S.one_mem <| by
        dsimp only; rw [Subalgebra.coe_one, ← htcomm S.one_mem, mul_one, one_mul]
      map_mul' := fun u v ↦ Subtype.ext <| hrc (htmem (S.mul_mem u.2 v.2))
        (S.mul_mem (htmem u.2) (htmem v.2)) <| by
          change tval (u.1 * v.1) * x j = (tval u.1 * tval v.1) * x j
          rw [← htcomm (S.mul_mem u.2 v.2), ← mul_assoc, htcomm u.2, mul_assoc,
            htcomm v.2, mul_assoc]
      map_zero' := Subtype.ext <| by simp [tval]
      map_add' := fun u v ↦ Subtype.ext <| hrc (htmem (S.add_mem u.2 v.2))
        (S.add_mem (htmem u.2) (htmem v.2)) <| by
          simp only [Subalgebra.coe_add]
          rw [← htcomm (S.add_mem u.2 v.2), mul_add, add_mul, ← htcomm u.2, ← htcomm v.2]
      commutes' := fun t ↦ Subtype.ext <| hrc (htmem (S.algebraMap_mem t))
          (S.algebraMap_mem t) <| by
        change tval (algebraMap k A t) * x j = algebraMap k A t * x j
        rw [← htcomm (S.algebraMap_mem t), Algebra.commutes] }
  have hθ_inj : Function.Injective θ := fun u v huv ↦ Subtype.ext <| by
    have hlin (a : A) (α : Fin n →₀ ℕ) : h.coords (tval a) α = h.sigma j (h.coords a α) * c α := by
      dsimp only [tval]; rw [Finsupp.sum, h.coords_finset_sum, finsupp_finset_sum_apply]
      simp_rw [h.coords_ι_mul_monomial]; by_cases hα : α ∈ (h.coords a).support
      · rw [Finset.sum_eq_single α (fun _ _ hβα ↦ Finsupp.single_eq_of_ne hβα.symm)
          (fun hna ↦ absurd hα hna), Finsupp.single_eq_same]
      · rw [Finset.sum_eq_zero (fun β hβ ↦ Finsupp.single_eq_of_ne fun hαβ : α = β ↦
          hα (hαβ ▸ hβ)), Finsupp.notMem_support_iff.mp hα, map_zero, zero_mul]
    rw [← h.coords_eq_iff]; ext α
    have huv_val : tval u.1 = tval v.1 := congrArg Subtype.val huv
    have heq : h.sigma j (h.coords u.1 α) * c α = h.sigma j (h.coords v.1 α) * c α := by
      rw [← hlin u.1 α, ← hlin v.1 α, huv_val]
    obtain ⟨uc, huc⟩ := hcu α
    exact h.sigma_injective j ((mul_one _).symm.trans (by
      rw [← Units.mul_inv uc, ← mul_assoc, huc, heq, ← huc, mul_assoc, Units.mul_inv, mul_one]))
  have hxj : x j ∈ quasiSubalgebra h hq (m + 1) := fun α hα i hi ↦ by
    rw [h.coords_var] at hα
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hα)
    simp [show i ≠ j from fun he ↦ absurd (he ▸ hi) (by simp [j])]
  let φ := liftAlgHom (σ := θ) (δ := 0)
    (Subalgebra.inclusion fun _ ha α hα i hi ↦ ha α hα i ((Nat.le_succ m).trans hi))
    ⟨x j, hxj⟩ fun u ↦ Subtype.ext <| by
      have h0 : (0 : TauCeti.SigmaDerivation θ) u = 0 := rfl
      rw [h0, map_zero, add_zero]; exact htcomm u.2
  refine ⟨θ, hθ_inj, ⟨AlgEquiv.ofBijective φ ⟨fun p q hpq ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩⟩⟩
  · have hφ (r : OreExtension θ 0) (d₀ : ℕ) (α : Fin n →₀ ℕ) (hα : ∀ i : Fin n, m ≤ i.1 → α i = 0) :
        h.coords (φ r).1 (α + Finsupp.single j d₀) = h.coords (r.coeff d₀).1 α := by
      have hr : (φ r).1 = ∑ d ∈ r.toFinsupp.support, (r.coeff d).1 * x j ^ d := by
        change (quasiSubalgebra h hq (m + 1)).val (φ r) = _
        conv_lhs => rw [← sum_monomial_eq r, map_sum, map_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]; dsimp only [φ]
        rw [liftAlgHom_C, liftAlgHom_X]; rfl
      rw [hr, h.coords_finset_sum, finsupp_finset_sum_apply]
      have ht (d : ℕ) : h.coords ((r.coeff d).1 * x j ^ d) (α + Finsupp.single j d₀) =
          if d = d₀ then h.coords (r.coeff d₀).1 α else 0 := by
        rw [hpow (r.coeff d).2 d]; split_ifs with hd
        · subst hd; exact Finsupp.mapDomain_apply_of_injective (add_left_injective _) _ _
        · rw [Finsupp.mapDomain_of_notMem_image_support]; rintro ⟨α', hα', hs⟩
          have hev := congrArg (fun f : Fin n →₀ ℕ ↦ f j) hs
          simp only [Finsupp.add_apply, (r.coeff d).2 α' hα' j le_rfl, hα j le_rfl,
            Finsupp.single_eq_same, zero_add] at hev; exact hd hev
      simp_rw [ht]; by_cases hd₀ : d₀ ∈ r.toFinsupp.support
      · simp [hd₀]
      · simp [show r.coeff d₀ = 0 by rw [coeff_def, Finsupp.notMem_support_iff.mp hd₀]]
    ext d; rw [← h.coords_eq_iff]; ext α
    by_cases hα : ∀ i : Fin n, m ≤ i.1 → α i = 0
    · rw [← hφ p d α hα, ← hφ q d α hα, hpq]
    · push Not at hα; obtain ⟨i, him, hne⟩ := hα
      have h0 (r : OreExtension θ 0) : h.coords (r.coeff d).1 α = 0 := by_contra fun hc0 ↦
        hne ((r.coeff d).2 α (Finsupp.mem_support_iff.mpr hc0) i him)
      rw [h0 p, h0 q]
  · let D := (h.coords b).support.sup (fun γ ↦ γ j)
    let slice : ℕ → A := fun d ↦ (h.coords b).sum fun γ r ↦
      if γ j = d then ι.toRingHom r * monomial x (γ - Finsupp.single j d) else 0
    have hsm (d : ℕ) : slice d ∈ S := fun α hα i hi ↦ by
      dsimp only [slice] at hα; rw [Finsupp.sum, h.coords_finset_sum] at hα
      obtain ⟨γ, hγ, hαγ⟩ := finsupp_exists_mem_support_of_sum hα; split_ifs at hαγ with hγd
      · rw [h.coords_ι_mul_monomial] at hαγ
        obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hαγ)
        rcases eq_or_ne i j with rfl | hij
        · simp [hγd]
        · simp [hb γ hγ i (Nat.lt_of_le_of_ne hi fun he ↦ hij (Fin.ext he.symm))]
      · rw [h.coords_zero] at hαγ; simp at hαγ
    refine ⟨∑ d ∈ Finset.range (D + 1), C ⟨slice d, hsm d⟩ * X ^ d, Subtype.ext ?_⟩
    have hpv : (φ (∑ d ∈ Finset.range (D + 1), C ⟨slice d, hsm d⟩ * X ^ d)).1 =
        ∑ d ∈ Finset.range (D + 1), slice d * x j ^ d := by
      change (quasiSubalgebra h hq (m + 1)).val (φ _) = _
      simp only [φ, map_sum, map_mul, map_pow, liftAlgHom_C, liftAlgHom_X]; rfl
    have hterm (d : ℕ) : slice d * x j ^ d = (h.coords b).sum fun γ r ↦
        if γ j = d then ι.toRingHom r * monomial x γ else 0 := by
      simp only [slice, Finsupp.sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      split_ifs with hγd
      · rw [mul_assoc, ← monomial_add_single_of_le x (fun i hi ↦ by_contra fun hlt ↦
          by have hi0 := hb γ hγ i (lt_of_not_ge hlt); simp [hi0] at hi) d,
          show (γ - Finsupp.single j d) + Finsupp.single j d = γ by
            ext i; by_cases hij : i = j <;> simp [hij, hγd]]
      · rw [zero_mul]
    rw [hpv]; simp_rw [hterm, Finsupp.sum]; rw [Finset.sum_comm]
    conv_rhs => rw [h.coords_spec b, Finsupp.sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [Finset.sum_eq_single (γ j) (fun _ _ hdγ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hdγ)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.le_sup (f := fun γ : Fin n →₀ ℕ ↦ γ j) hγ))) hnot),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

end LezamaReyesAux

/-- Iterated injective Ore extension theorem with explicit unit hypothesis on `d_{i,j}`. -/
theorem IsQuasiCommutative.isIteratedInjOreExtension_of_isUnit {k : Type*} {R A : Type u}
    [CommSemiring k] [Ring R] [Algebra k R] [Ring A] [Algebra k A] {ι : R →ₐ[k] A}
    {n : ℕ} {x : Fin n → A} {h : IsSkewPBWExtension ι.toRingHom n x}
    (hq : h.IsQuasiCommutative) (hu : ∀ i j : Fin n, i < j → IsUnit (h.mulVarCoeff i j)) :
    PaperLib.OreExtension.IsIteratedInjOreExtension k R n A := by
  have hstep : ∀ m : ℕ, m ≤ n →
      PaperLib.OreExtension.IsIteratedInjOreExtension k R m (quasiSubalgebra h hq m) := by
    intro m; induction m with
    | zero => intro _; exact .zero (quasiSubalgebraZeroEquiv h hq)
    | succ m ih =>
      intro hm; obtain ⟨θ, hθ, ⟨e⟩⟩ := quasiSubalgebra_step h hq hu (Nat.lt_of_succ_le hm)
      exact .succ θ 0 hθ (ih (Nat.le_of_succ_le hm)) e
  exact (hstep n le_rfl).trans_algEquiv ((Subalgebra.equivOfEq _ _ (eq_top_iff.mpr
    fun _ _ _ _ i hi ↦ absurd i.isLt (not_lt_of_ge hi))).trans Subalgebra.topEquiv)

/-- Iterated injective Ore extension theorem over a Dedekind-finite base ring `R`. -/
theorem IsQuasiCommutative.isIteratedInjOreExtension {k : Type*} {R A : Type u}
    [CommSemiring k] [Ring R] [Algebra k R] [IsDedekindFiniteMonoid R] [Ring A] [Algebra k A]
    {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A} {h : IsSkewPBWExtension ι.toRingHom n x}
    (hq : h.IsQuasiCommutative) : PaperLib.OreExtension.IsIteratedInjOreExtension k R n A :=
  hq.isIteratedInjOreExtension_of_isUnit fun i j _ ↦ hq.isUnit_mulVarCoeff i j

end LezamaReyes

end IsSkewPBWExtension

section Witnesses

open TauCeti (OreExtension)
open TauCeti.OreExtension

theorem oreExtension_isSkewPBWExtension {k R : Type*} [CommSemiring k] [Ring R] [Nontrivial R]
    [Algebra k R] (σ : R →ₐ[k] R) (hσ : Function.Injective σ)
    (δ : TauCeti.SigmaDerivation σ) :
    IsSkewPBWExtension (CAlgHom (σ := σ) (δ := δ)).toRingHom 1 (fun _ : Fin 1 ↦ X) := by
  have hC (r : R) : (CAlgHom (σ := σ) (δ := δ)).toRingHom r = C r := CAlgHom_eq_C r
  refine { injective := fun _ _ hab ↦ CRingHom_injective (by simpa [CRingHom_eq_C, hC] using hab),
           notMem_range := fun _ ⟨r, hr⟩ ↦ by
             have h1 := congrArg (fun p : OreExtension σ δ ↦ p.coeff 1) hr
             rw [hC] at h1; simp at h1,
           basis_unique := fun a ↦ ?_,
           mul_coeff := fun _ r hr ↦ ⟨σ r, δ r, fun h0 ↦ hr (hσ (h0.trans (map_zero σ).symm)),
             by rw [hC, hC, hC]; exact X_mul_C r⟩,
           mul_var := fun _ _ ↦ ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩ }
  let c : (Fin 1 →₀ ℕ) →₀ R := a.toFinsupp.mapDomain (fun d ↦ Finsupp.single 0 d)
  have hm (α : Fin 1 →₀ ℕ) : monomial (fun _ : Fin 1 ↦ (X : OreExtension σ δ)) α = X ^ α 0 := by
    rw [monomial_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  have hs : Function.Injective (fun d : ℕ ↦ Finsupp.single (0 : Fin 1) d) :=
    fun _ _ h ↦ by simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h
  have ht (c' : (Fin 1 →₀ ℕ) →₀ R) (d : ℕ) :
      (c'.sum fun α r ↦ (CAlgHom (σ := σ) (δ := δ)).toRingHom r *
        monomial (fun _ : Fin 1 ↦ (X : OreExtension σ δ)) α).coeff d =
        c' (Finsupp.single 0 d) := by
    change (∑ α ∈ c'.support, (CAlgHom (σ := σ) (δ := δ)).toRingHom (c' α) *
      monomial (fun _ ↦ X) α).coeff d = _
    rw [finsetSum_coeff]
    have hf (β : Fin 1 →₀ ℕ) :
        ((CAlgHom (σ := σ) (δ := δ)).toRingHom (c' β) * monomial (fun _ ↦ X) β).coeff d =
          if β = Finsupp.single 0 d then c' β else 0 := by
      have hβ0 : β = Finsupp.single 0 d ↔ β 0 = d :=
        ⟨fun h ↦ by rw [h, Finsupp.single_eq_same],
         fun h ↦ Finsupp.ext fun i ↦ by obtain rfl := Fin.eq_zero i; simp [h]⟩
      rw [hC, hm, C_mul_X_pow_eq_monomial, coeff_monomial]
      simp only [hβ0]
    simp_rw [hf]
    by_cases hmem : Finsupp.single 0 d ∈ c'.support
    · rw [Finset.sum_eq_single _ (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
        (fun hna ↦ absurd hmem hna), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [Finset.sum_eq_zero fun β hβ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (by subst h; exact hβ) hmem, Finsupp.notMem_support_iff.mp hmem]
  have hc_sum : c.sum (fun α r ↦ (CAlgHom (σ := σ) (δ := δ)).toRingHom r *
      monomial (fun _ : Fin 1 ↦ (X : OreExtension σ δ)) α) = a := by
    ext d; rw [ht c d]; dsimp only [c]; rw [Finsupp.mapDomain_apply_of_injective hs, coeff_def]
  refine ⟨c, hc_sum.symm, fun c' hc' ↦ Finsupp.ext fun α ↦ ?_⟩
  have hα : α = Finsupp.single 0 (α 0) := Finsupp.ext fun i ↦ by obtain rfl := Fin.eq_zero i; simp
  rw [hα, ← ht c' (α 0), ← hc', ← ht c (α 0), hc_sum]


theorem exists_isQuasiCommutative_not_isUnit :
    ∃ (R A : Type) (_ : Ring R) (_ : Ring A) (ι : R →+* A) (x : Fin 2 → A)
      (h : IsSkewPBWExtension ι 2 x), h.IsQuasiCommutative ∧ ¬ IsUnit (h.mulVarCoeff 0 1) := by
  classical
  let V := (ℕ × ℕ) →₀ ℚ; let R := Module.End ℚ V
  let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + 1, p.2)
  have hf : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
  let shiftUp : R := Finsupp.lmapDomain ℚ ℚ f
  let shiftDown : R :=
    { toFun := fun v ↦ Finsupp.comapDomain f v hf.injOn
      map_add' := fun _ _ ↦ by ext p; rfl
      map_smul' := fun _ _ ↦ by ext p; rfl }
  have hdu : shiftDown * shiftUp = 1 := LinearMap.ext fun v ↦ Finsupp.ext fun p ↦ by
    change Finsupp.comapDomain f (Finsupp.lmapDomain ℚ ℚ f v) hf.injOn p = v p
    rw [Finsupp.comapDomain_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_apply_of_injective hf]
  have hud : shiftUp * shiftDown ≠ 1 := fun h1 ↦ by
    have h0 := congrArg (fun g : R ↦ g (Finsupp.single (0, 0) 1) (0, 0)) h1
    have hd0 : shiftDown (Finsupp.single (0, 0) (1 : ℚ)) = 0 := Finsupp.ext fun p ↦ by
      change Finsupp.comapDomain f (Finsupp.single (0, 0) (1 : ℚ)) hf.injOn p = 0
      rw [Finsupp.comapDomain_apply, Finsupp.single_eq_of_ne (fun h ↦ by cases h)]
    change shiftUp (shiftDown (Finsupp.single (0, 0) 1)) (0, 0) = _ at h0
    rw [hd0, map_zero, show (1 : R) (Finsupp.single (0, 0) (1 : ℚ)) =
      Finsupp.single (0, 0) 1 from rfl, Finsupp.zero_apply, Finsupp.single_eq_same] at h0
    exact zero_ne_one h0
  have hnu : ¬ IsUnit shiftUp := fun ⟨u, hu⟩ ↦ hud <| by
    have hinv : shiftDown = (u⁻¹ : Rˣ) := by
      calc shiftDown = shiftDown * ((u : R) * (u⁻¹ : Rˣ)) := by simp
        _ = (u⁻¹ : Rˣ) := by rw [← mul_assoc, hu, hdu, one_mul]
    rw [← hu, hinv, Units.mul_inv]
  let emb : ℕ → V →ₗ[ℚ] V := fun a ↦ Finsupp.lmapDomain ℚ ℚ (fun p ↦ (a, Nat.pairEquiv p))
  have hemb_inj (a : ℕ) : Function.Injective (emb a) :=
    Finsupp.mapDomain_injective fun _ _ h ↦ Nat.pairEquiv.injective (Prod.mk.inj h).2
  have hep (a : ℕ) (p : ℕ × ℕ) :
      emb a (Finsupp.single p (1 : ℚ)) = Finsupp.single (a, Nat.pairEquiv p) 1 := by
    dsimp only [emb]; rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  let σ₀_fun : R → R := fun r ↦ Finsupp.lsum ℚ (fun ab : ℕ × ℕ ↦
    LinearMap.toSpanSingleton ℚ V (emb ab.1 (r (Finsupp.single (Nat.pairEquiv.symm ab.2) 1))))
  have hσ₀_s (r : R) (a b : ℕ) : σ₀_fun r (Finsupp.single (a, b) 1) =
      emb a (r (Finsupp.single (Nat.pairEquiv.symm b) 1)) := by
    dsimp only [σ₀_fun]; rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
  have hσ₀_emb (r : R) (a : ℕ) (w : V) : σ₀_fun r (emb a w) = emb a (r w) := by
    induction w using Finsupp.induction with
    | zero => simp
    | single_add p t w _ _ ih =>
      rw [map_add, map_add, map_add, map_add, ih]
      congr 1; rw [show Finsupp.single p t = t • Finsupp.single p (1 : ℚ) by simp]
      rw [map_smul, map_smul, map_smul, map_smul, hep, hσ₀_s, Nat.pairEquiv.symm_apply_apply]
  have hExt {g₁ g₂ : R} (hfg : ∀ a b, g₁ (Finsupp.single (a, b) 1) = g₂ (Finsupp.single (a, b) 1)) :
      g₁ = g₂ := Finsupp.lhom_ext' fun ⟨a, b⟩ ↦ LinearMap.ext_ring (hfg a b)
  let σ₀ : R →ₐ[ℚ] R :=
    { toFun := σ₀_fun
      map_one' := hExt fun a b ↦ by
        change σ₀_fun 1 (Finsupp.single (a, b) 1) = Finsupp.single (a, b) 1
        rw [hσ₀_s]; change emb a (Finsupp.single (Nat.pairEquiv.symm b) 1) = _
        rw [hep, Nat.pairEquiv.apply_symm_apply]
      map_mul' := fun r₁ r₂ ↦ hExt fun a b ↦ by
        change σ₀_fun (r₁ * r₂) (Finsupp.single (a, b) 1) =
          σ₀_fun r₁ (σ₀_fun r₂ (Finsupp.single (a, b) 1))
        rw [hσ₀_s]; change emb a (r₁ (r₂ _)) = _; rw [← hσ₀_emb, hσ₀_s]
      map_zero' := hExt fun a b ↦ by rw [hσ₀_s, LinearMap.zero_apply, map_zero]; rfl
      map_add' := fun r₁ r₂ ↦ hExt fun a b ↦ by
        rw [LinearMap.add_apply, hσ₀_s, LinearMap.add_apply, map_add, hσ₀_s, hσ₀_s]
      commutes' := fun t ↦ hExt fun a b ↦ by
        change σ₀_fun (t • (1 : R)) (Finsupp.single (a, b) 1) =
          (t • (1 : R)) (Finsupp.single (a, b) 1)
        rw [hσ₀_s, LinearMap.smul_apply, LinearMap.smul_apply]
        change emb a (t • Finsupp.single (Nat.pairEquiv.symm b) 1) = t • Finsupp.single (a, b) 1
        rw [map_smul, hep, Nat.pairEquiv.apply_symm_apply] }
  have hσ₀_inj : Function.Injective σ₀ := fun r₁ r₂ h12 ↦
    Finsupp.lhom_ext' fun u ↦ LinearMap.ext_ring <| by
      have hev := congrArg (fun g : R ↦ g (Finsupp.single (0, Nat.pairEquiv u) 1)) h12
      change σ₀_fun r₁ _ = σ₀_fun r₂ _ at hev
      rw [hσ₀_s, hσ₀_s, Nat.pairEquiv.symm_apply_apply] at hev; exact hemb_inj 0 hev
  have hcomm (r : R) : shiftUp * σ₀ r = σ₀ r * shiftUp := hExt fun a b ↦ by
    have hs : shiftUp (Finsupp.single (a, b) (1 : ℚ)) = Finsupp.single (a + 1, b) 1 := by
      dsimp only [shiftUp]; rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have he (w : V) : shiftUp (emb a w) = emb (a + 1) w := by
      ext ⟨c, d⟩; dsimp only [shiftUp, emb, f]
      rw [Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
        ← Finsupp.mapDomain_comp]; rfl
    change shiftUp (σ₀_fun r _) = σ₀_fun r (shiftUp _); rw [hσ₀_s, hs, hσ₀_s, he]
  let B := OreExtension σ₀ 0
  let τ : B →ₐ[ℚ] B := liftAlgHom CAlgHom (C shiftUp * X) fun r ↦ by
    rw [CAlgHom_eq_C, CAlgHom_eq_C, TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero,
      add_zero, mul_assoc, X_mul_C, TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero,
      add_zero, ← mul_assoc, ← C_mul, hcomm r, C_mul, mul_assoc]
  let A := OreExtension τ 0; let ι : R →+* A := CRingHom.comp CRingHom
  let x : Fin 2 → A := ![C (X : B), X]
  have hι_eq (r : R) : ι r = C (C r) := by
    dsimp only [ι]; rw [RingHom.comp_apply, CRingHom_eq_C, CRingHom_eq_C]
  have hx0 : x 0 = C (X : B) := rfl; have hx1 : x 1 = (X : A) := rfl
  have hm (r : R) (α : Fin 2 →₀ ℕ) : ι r * monomial x α = C (C r * (X : B) ^ α 0) * X ^ α 1 := by
    rw [monomial_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_cons, List.prod_nil, mul_one, hx0, show (Fin.succ 0 : Fin 2) = 1 from rfl, hx1,
      hι_eq, ← mul_assoc, ← CRingHom_eq_C (σ := τ) (δ := 0) (a := (X : B)), ← map_pow,
      CRingHom_eq_C, ← C_mul]
  have hα_iff (α : Fin 2 →₀ ℕ) (d₁ d₂ : ℕ) :
      α = Finsupp.single 0 d₁ + Finsupp.single 1 d₂ ↔ α 0 = d₁ ∧ α 1 = d₂ := by
    refine ⟨fun h ↦ by subst h; simp [Finsupp.single_eq_of_ne],
      fun ⟨h1, h2⟩ ↦ Finsupp.ext fun i ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp [h1]
    · obtain rfl := Fin.eq_zero j; simp [h2]
  have hcs (c' : (Fin 2 →₀ ℕ) →₀ R) (d₁ d₂ : ℕ) :
      ((c'.sum fun α r ↦ ι r * monomial x α).coeff d₂).coeff d₁ =
        c' (Finsupp.single 0 d₁ + Finsupp.single 1 d₂) := by
    change ((∑ α ∈ c'.support, ι (c' α) * monomial x α).coeff d₂).coeff d₁ = _
    rw [finsetSum_coeff, finsetSum_coeff]
    have ht (α : Fin 2 →₀ ℕ) : ((ι (c' α) * monomial x α).coeff d₂).coeff d₁ =
        if α = Finsupp.single 0 d₁ + Finsupp.single 1 d₂ then c' α else 0 := by
      rw [hm, C_mul_X_pow_eq_monomial, coeff_monomial]
      simp only [hα_iff]
      by_cases h2 : α 1 = d₂
      · simp [h2, C_mul_X_pow_eq_monomial, coeff_monomial]
      · simp [h2]
    simp_rw [ht]
    by_cases hmem : Finsupp.single 0 d₁ + Finsupp.single 1 d₂ ∈ c'.support
    · rw [Finset.sum_eq_single _ (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
        (fun hna ↦ absurd hmem hna), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [Finset.sum_eq_zero fun α hα ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (by subst h; exact hα) hmem, Finsupp.notMem_support_iff.mp hmem]
  have hbasis : ∀ a : A, ∃! c : (Fin 2 →₀ ℕ) →₀ R, a = c.sum fun α r ↦ ι r * monomial x α := by
    intro a
    let c : (Fin 2 →₀ ℕ) →₀ R := a.toFinsupp.sum fun d₂ p ↦
      p.toFinsupp.mapDomain fun d₁ ↦ Finsupp.single 0 d₁ + Finsupp.single 1 d₂
    have hsum : c.sum (fun α r ↦ ι r * monomial x α) = a := by
      dsimp only [c]; rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ by simp [add_mul]),
        Finsupp.sum]
      conv_rhs => rw [← sum_monomial_eq a]
      refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      rw [← coeff_def, Finsupp.sum_mapDomain_index (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp [add_mul]),
        Finsupp.sum]
      conv_rhs => rw [← C_mul_X_pow_eq_monomial, ← sum_monomial_eq (a.coeff d₂),
        ← CRingHom_eq_C (σ := τ) (δ := 0), map_sum]; simp only [CRingHom_eq_C]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun d₁ _ ↦ by
        rw [hm, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_same, add_zero, zero_add, ← C_mul_X_pow_eq_monomial, coeff_def,
          coeff_def]
    refine ⟨c, hsum.symm, fun c' hc' ↦ Finsupp.ext fun α ↦ ?_⟩
    have hα : α = Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1) :=
      (hα_iff α (α 0) (α 1)).2 ⟨rfl, rfl⟩
    have h1 := hcs c (α 0) (α 1); have h2 := hcs c' (α 0) (α 1)
    rw [hsum] at h1; rw [← hc'] at h2; rw [← hα] at h1 h2; exact h2.symm.trans h1
  have h01 : x 1 * x 0 = ι shiftUp * (x 0 * x 1) := by
    have hmul : (X : A) * C (X : B) = C (τ X) * X := by
      rw [X_mul_C, TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
    rw [hx1, hx0, hmul, liftAlgHom_X, C_mul, hι_eq, mul_assoc]
  have hsu : shiftUp ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun g : R ↦ g (Finsupp.single (0, 0) (1 : ℚ)) (0, 0)) hdu
    rw [h0, mul_zero, LinearMap.zero_apply, Finsupp.zero_apply,
      show (1 : R) (Finsupp.single (0, 0) (1 : ℚ)) = Finsupp.single (0, 0) 1 from rfl,
      Finsupp.single_eq_same] at h1
    exact zero_ne_one (α := ℚ) h1
  have hsd : shiftDown ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun g : R ↦ g (Finsupp.single (0, 0) (1 : ℚ)) (0, 0)) hdu
    rw [h0, zero_mul, LinearMap.zero_apply, Finsupp.zero_apply,
      show (1 : R) (Finsupp.single (0, 0) (1 : ℚ)) = Finsupp.single (0, 0) 1 from rfl,
      Finsupp.single_eq_same] at h1
    exact zero_ne_one (α := ℚ) h1
  have h0ι (r : R) : x 0 * ι r = ι (σ₀ r) * x 0 := by
    rw [hx0, hι_eq, hι_eq, ← C_mul, ← C_mul, X_mul_C, TauCeti.SigmaDerivation.coe_zero,
      Pi.zero_apply, map_zero, add_zero]
  have h1ι (r : R) : x 1 * ι r = ι r * x 1 := by
    have hτC : τ (C r) = C r := by dsimp only [τ]; rw [liftAlgHom_C, CAlgHom_eq_C]
    rw [hx1, hι_eq, X_mul_C, TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply,
      map_zero, add_zero, hτC]
  let h : IsSkewPBWExtension ι 2 x :=
    { injective := CRingHom_injective.comp CRingHom_injective
      notMem_range := fun i ↦ by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · rintro ⟨r, hr⟩
          have he := congrArg (fun p : A ↦ (p.coeff 0).coeff 1) hr
          rw [hι_eq, hx0] at he; simp at he
        · obtain rfl := Fin.eq_zero j; rintro ⟨r, hr⟩
          have he := congrArg (fun p : A ↦ p.coeff 1) hr
          rw [hι_eq, show x (Fin.succ 0) = (X : A) from rfl] at he; simp at he
      basis_unique := hbasis
      mul_coeff := fun i r hr ↦ by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact ⟨σ₀ r, 0, fun h0 ↦ hr (hσ₀_inj (h0.trans (map_zero σ₀).symm)),
            by rw [h0ι, map_zero, add_zero]⟩
        · obtain rfl := Fin.eq_zero j; exact ⟨r, 0, hr,
            by rw [show Fin.succ (0 : Fin 1) = 1 from rfl, h1ι, map_zero, add_zero]⟩
      mul_var := fun i j ↦ by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩
        · obtain rfl := Fin.eq_zero j'
          exact ⟨shiftUp, hsu, 0, fun _ ↦ 0, by simp [show Fin.succ (0 : Fin 1) = 1 from rfl, h01]⟩
        · obtain rfl := Fin.eq_zero i'; refine ⟨shiftDown, hsd, 0, fun _ ↦ 0, ?_⟩
          have h10 : ι shiftDown * (x 1 * x 0) = x 0 * x 1 := by
            rw [h01, ← mul_assoc, ← map_mul, hdu, map_one, one_mul]
          simp [show Fin.succ (0 : Fin 1) = 1 from rfl, h10]
        · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
          exact ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩ }
  refine ⟨R, A, inferInstance, inferInstance, ι, x, h,
    h.isQuasiCommutative_def.mpr ⟨?_, h.isSemiCommutative_def.mpr ?_⟩, ?_⟩
  · exact h.isEndomorphismType_iff.mpr fun i r ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [h0ι r, ((h.mul_coeff_unique 0 (c := σ₀ r) (b := 0)
          (by rw [h0ι r, map_zero, add_zero])).1).symm]
      · obtain rfl := Fin.eq_zero j
        rw [show Fin.succ (0 : Fin 1) = 1 from rfl, h1ι r,
          ((h.mul_coeff_unique 1 (c := r) (b := 0) (by rw [h1ι r, map_zero, add_zero])).1).symm]
  · intro i j; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact ⟨1, one_ne_zero, by simp⟩
    · obtain rfl := Fin.eq_zero j'
      exact ⟨shiftUp, hsu, by simpa [show Fin.succ (0 : Fin 1) = 1 from rfl] using h01⟩
    · obtain rfl := Fin.eq_zero i'
      exact ⟨shiftDown, hsd, by
        simp [show Fin.succ (0 : Fin 1) = 1 from rfl, h01, ← mul_assoc, ← map_mul, hdu]⟩
    · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'; exact ⟨1, one_ne_zero, by simp⟩
  · have hcoeff : shiftUp = h.mulVarCoeff 0 1 := h.eq_mulVarCoeff_of_le
      (by decide : (0 : Fin 2) ≤ 1) (r0 := 0) (rk := fun _ ↦ 0) (by simp [h01])
    rw [← hcoeff]; exact hnu

end Witnesses

end SkewPBW
