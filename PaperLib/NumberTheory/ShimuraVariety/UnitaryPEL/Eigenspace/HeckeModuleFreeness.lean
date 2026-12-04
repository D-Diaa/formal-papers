/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.OrzechProperty
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Support
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Taylor–Wiles–Kisin Hecke Module Freeness, Auslander–Buchsbaum Depth Matching, and `R = 𝕋`

This module formalizes the commutative-algebra core of Taylor–Wiles–Kisin / Diamond–Fujiwara /
Taylor–Thorne patching for Hecke modules over regular local rings and deformation rings:

1. **Nakayama lifting and Auslander–Buchsbaum freeness over regular local rings**:
   `surjective_of_surjective_mod_maximalIdeal`, the regular-element lifting step
   `exists_linearEquiv_fin_of_quotSMulTop_free`, and the full Auslander–Buchsbaum / Serre
   freeness theorem (`auslanderBuchsbaum_free_of_isWeaklyRegular_maximalIdeal` and
   `auslanderBuchsbaum_free_of_isRegular_maximalIdeal`): over a Noetherian local ring `(S, 𝔪)`,
   any finitely generated `S`-module `M` admitting an `M`-regular sequence `rs` with
   `Ideal.ofList rs = 𝔪` (`depth_S(M) = dim(S)`) is a finite free `S`-module
   (`∃ k, Nonempty ((Fin k → S) ≃ₗ[S] M)`), with `0 < k` whenever `M` is nontrivial.
2. **Balanced-module local freeness (Diamond–Fujiwara / Taylor–Wiles–Kisin)**:
   `free_and_r_eq_t_of_balanced_generators`: if `R` is finite free of rank `k` over `S`, `M` is
   finite free of rank `r` over `S`, and `M` is generated over `R` by `m` elements with
   `m * k = r`, then `M ≃ₗ[R] (Fin m → R)` via Vasconcelos / Orzech surjectivity-to-bijectivity,
   and whenever `0 < m`, `M` is faithful over `R` and `R ≃+* heckeQuotient R M` (`R = 𝕋`).
3. **Module support, Taylor's avoiding-`R = 𝕋` nilradical theorem, and `R^red ≃ 𝕋^red`**:
   `heckeQuotient R M := R ⧸ Module.annihilator R M`, `r_eq_t_of_faithful_module`,
   `taylor_nilradical_of_minimalPrimes_support` (if `Module.support R M` contains every minimal
   prime `𝔭 ∈ minimalPrimes R`, then `Module.annihilator R M ≤ nilradical R`,
   `(R ⧸ nilradical R) ≃+* (𝕋 ⧸ nilradical 𝕋)`, and every ring homomorphism `R →+* L` into a
   reduced ring `L` factors uniquely through `𝕋`), and the combined patched-module theorem
   `patched_hecke_module_freeness_and_reduced_r_eq_t`.
4. **Concrete non-vacuity witnesses**: explicit witnesses over `ZMod 5`, `ℤ × ℤ`, and the
   non-reduced ring `ℚ[X] ⧸ Ideal.span {X^2}` (genuinely exhibiting `R ≠ 𝕋` with `R^red ≃ 𝕋^red`).

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press, 1987, Ch. 16–19.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, revised ed., Cambridge Studies in Adv. Math.
  39, Cambridge Univ. Press, 1998, Ch. 1.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math.
  (2) 141 (1995), 553–572.
* F. Diamond, *The Taylor–Wiles construction and multiplicity one*, Invent. Math. 128 (1997),
  379–391.
* R. Taylor, *Automorphy for some `ℓ`-adic lifts of automorphic mod `ℓ` Galois representations
  II*, Publ. Math. IHÉS 108 (2008), 183–239.
* M. Kisin, *Moduli of finite flat group schemes, and modularity*, Ann. of Math. (2) 170 (2009),
  1085–1180.
* J. A. Thorne, *On the automorphy of `ℓ`-adic Galois representations with small residual
  image*, J. Inst. Math. Jussieu 11 (2012), 855–920.
-/

public section

namespace PaperLib.HeckeModuleFreeness

open RingTheory.Sequence
open scoped BigOperators Pointwise

/-! ## Section 1: Nakayama Surjectivity and Auslander–Buchsbaum Regular-Sequence Freeness -/

section AuslanderBuchsbaumFreeness

/-- **Nakayama surjectivity over a local ring**: if `M` is a finitely generated module over a
local ring `(R, 𝔪)` and `Φ : N →ₗ[R] M` is surjective modulo an ideal `I ≤ 𝔪`, then `Φ` is
surjective. -/
theorem surjective_of_surjective_mod_maximalIdeal {R M N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N]
    {I : Ideal R} (hI : I ≤ IsLocalRing.maximalIdeal R) (Φ : N →ₗ[R] M)
    (hmod : ∀ m : M, ∃ n : N, m - Φ n ∈ I • (⊤ : Submodule R M)) :
    Function.Surjective Φ := by
  have htop : (⊤ : Submodule R M) ≤ LinearMap.range Φ ⊔ I • (⊤ : Submodule R M) := by
    intro m _
    rcases hmod m with ⟨n, hn⟩
    have hsum : m = Φ n + (m - Φ n) := by abel
    rw [hsum]
    exact Submodule.add_mem_sup (LinearMap.mem_range.mpr ⟨n, rfl⟩) hn
  have hle : (⊤ : Submodule R M) ≤ LinearMap.range Φ :=
    Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (hI.trans (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge) htop
  exact LinearMap.range_eq_top.mp (top_le_iff.mp hle)

/-- **Regular-element freeness lifting step**: over a Noetherian local ring `(R, 𝔪)`, if `M` is
finitely generated, `r ∈ 𝔪` is `M`-regular (`IsSMulRegular M r`), and `QuotSMulTop r M` is a
free `(R ⧸ Ideal.span {r})`-module of finite rank `k`, then `M` is a free `R`-module of rank `k`.
-/
theorem exists_linearEquiv_fin_of_quotSMulTop_free {R M : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    {r : R} (hr_mem : r ∈ IsLocalRing.maximalIdeal R) (hr_reg : IsSMulRegular M r) {k : ℕ}
    (e : (Fin k → (R ⧸ Ideal.span ({r} : Set R))) ≃ₗ[R ⧸ Ideal.span ({r} : Set R)]
      QuotSMulTop r M) :
    Nonempty ((Fin k → R) ≃ₗ[R] M) := by
  classical
  have hlift : ∀ j : Fin k, ∃ m : M,
      (Submodule.Quotient.mk m : QuotSMulTop r M) = e (Pi.single j 1) :=
    fun j ↦ Submodule.mkQ_surjective _ (e (Pi.single j 1))
  choose m hm using hlift
  let Φ : (Fin k → R) →ₗ[R] M :=
    { toFun := fun c ↦ ∑ j : Fin k, c j • m j
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  have hmk_Φ : ∀ c : Fin k → R,
      (Submodule.Quotient.mk (Φ c) : QuotSMulTop r M) =
        e (fun j ↦ Ideal.Quotient.mk (Ideal.span ({r} : Set R)) (c j)) := by
    intro c
    have hvec : (fun j : Fin k ↦ Ideal.Quotient.mk (Ideal.span ({r} : Set R)) (c j)) =
        ∑ j : Fin k, Ideal.Quotient.mk (Ideal.span ({r} : Set R)) (c j) • Pi.single j 1 := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hvec, map_sum]
    change (Submodule.mkQ (r • (⊤ : Submodule R M))) (∑ j : Fin k, c j • m j) =
      ∑ j : Fin k, e (Ideal.Quotient.mk (Ideal.span ({r} : Set R)) (c j) • Pi.single j 1)
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, ← hm j]
    rfl
  have hspan_le : Ideal.span ({r} : Set R) ≤ IsLocalRing.maximalIdeal R :=
    (Ideal.span_singleton_le_iff_mem _).mpr hr_mem
  have hsurj : Function.Surjective Φ := by
    refine surjective_of_surjective_mod_maximalIdeal hspan_le Φ fun x ↦ ?_
    let y := e.symm (Submodule.Quotient.mk x)
    choose c hc using fun j : Fin k ↦ Ideal.Quotient.mk_surjective (I := Ideal.span ({r} : Set R))
      (y j)
    refine ⟨c, ?_⟩
    have hq_eq : (Submodule.Quotient.mk (Φ c) : QuotSMulTop r M) = Submodule.Quotient.mk x := by
      rw [hmk_Φ c]
      have hcy : (fun j : Fin k ↦ Ideal.Quotient.mk (Ideal.span ({r} : Set R)) (c j)) = y :=
        funext hc
      rw [hcy, e.apply_symm_apply]
    have hmem : x - Φ c ∈ (r • (⊤ : Submodule R M)) := by
      rw [← Submodule.Quotient.eq]
      exact hq_eq.symm
    rwa [← Submodule.ideal_span_singleton_smul] at hmem
  have hker_le : LinearMap.ker Φ ≤ Ideal.span ({r} : Set R) • LinearMap.ker Φ := by
    intro c hc
    have hΦc : Φ c = 0 := LinearMap.mem_ker.mp hc
    have he0 : e (fun j ↦ Ideal.Quotient.mk (Ideal.span ({r} : Set R)) (c j)) = 0 := by
      rw [← hmk_Φ c, hΦc]
      rfl
    have hcbar0 : (fun j : Fin k ↦ Ideal.Quotient.mk (Ideal.span ({r} : Set R)) (c j)) = 0 :=
      e.injective (he0.trans (map_zero e).symm)
    have hdvd : ∀ j : Fin k, r ∣ c j := by
      intro j
      have hj : Ideal.Quotient.mk (Ideal.span ({r} : Set R)) (c j) = 0 := congrFun hcbar0 j
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hj)
    choose d hd using hdvd
    have hceq : c = r • d := funext hd
    have hΦd0 : Φ d = 0 := by
      apply hr_reg
      dsimp only
      rw [smul_zero, ← map_smul, ← hceq, hΦc]
    rw [hceq]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) (LinearMap.mem_ker.mpr hΦd0)
  have hker_fg : (LinearMap.ker Φ).FG := IsNoetherian.noetherian (LinearMap.ker Φ)
  have hker_bot : LinearMap.ker Φ = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span ({r} : Set R)) (LinearMap.ker Φ)
      hker_fg hker_le (hspan_le.trans (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge)
  exact ⟨LinearEquiv.ofBijective Φ ⟨LinearMap.ker_eq_bot.mp hker_bot, hsurj⟩⟩

private lemma exists_linearEquiv_fin_of_maximalIdeal_eq_bot {R : Type*} [CommRing R]
    [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hbot : IsLocalRing.maximalIdeal R = ⊥) :
    ∃ k : ℕ, Nonempty ((Fin k → R) ≃ₗ[R] M) := by
  classical
  have hunit : ∀ x : R, x ≠ 0 → IsUnit x := by
    intro x hx
    by_contra hnu
    have hmem : x ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal x).mpr hnu
    rw [hbot, Submodule.mem_bot] at hmem
    exact hx hmem
  have hex_surj : ∃ n : ℕ, ∃ Φ : (Fin n → R) →ₗ[R] M, Function.Surjective Φ := by
    obtain ⟨s, hs⟩ := ‹Module.Finite R M›
    let e := s.equivFin
    let g : Fin s.card → M := fun i ↦ (e.symm i).1
    let Ψ₀ : (Fin s.card → R) →ₗ[R] M :=
      { toFun := fun c ↦ ∑ i : Fin s.card, c i • g i
        map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r a ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
    refine ⟨s.card, Ψ₀, fun m ↦ ?_⟩
    have hm : m ∈ Submodule.span R (s : Set M) := by rw [hs]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · intro x hx
      refine ⟨Pi.single (e ⟨x, hx⟩) 1, ?_⟩
      simp [Ψ₀, g, Pi.single_apply]
    · exact ⟨0, map_zero Ψ₀⟩
    · rintro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
      exact ⟨cx + cy, by rw [map_add, hcx, hcy]⟩
    · rintro r x _ ⟨cx, hcx⟩
      exact ⟨r • cx, by rw [map_smul, hcx]⟩
  let n := Nat.find hex_surj
  obtain ⟨Φ, hΦ_surj⟩ := Nat.find_spec hex_surj
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    by_contra hc0
    have hex_j : ∃ j : Fin n, c j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc0 (funext hall)
    rcases hex_j with ⟨j₀, hj₀⟩
    obtain ⟨u, hu⟩ := hunit (c j₀) hj₀
    have hn_pos : 0 < n := Fin.pos j₀
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
    have hlt : m < n := by omega
    have hnot : ¬∃ Ψ : (Fin m → R) →ₗ[R] M, Function.Surjective Ψ := Nat.find_min hex_surj hlt
    apply hnot
    let j₀' : Fin (m + 1) := j₀.cast hm_eq
    let emb : Fin m → Fin n := fun i ↦ (j₀'.succAbove i).cast hm_eq.symm
    let Ψ : (Fin m → R) →ₗ[R] M :=
      { toFun := fun d ↦ Φ (fun j ↦ ∑ i : Fin m, if emb i = j then d i else 0)
        map_add' := fun a b ↦ by
          rw [← map_add]
          congr 1; ext j
          simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp
        map_smul' := fun r a ↦ by
          rw [RingHom.id_apply, ← map_smul]
          congr 1; ext j
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp }
    refine ⟨Ψ, fun x ↦ ?_⟩
    obtain ⟨v, hv⟩ := hΦ_surj x
    let α : R := v j₀ * (u⁻¹ : Rˣ)
    let w : Fin n → R := v - α • c
    have hw_j₀ : w j₀ = 0 := by
      change v j₀ - α * c j₀ = 0
      dsimp only [α]
      rw [← hu, mul_assoc, Units.inv_mul, mul_one, sub_self]
    have hΦw : Φ w = x := by
      dsimp only [w]
      rw [map_sub, map_smul, LinearMap.mem_ker.mp hc, smul_zero, sub_zero, hv]
    refine ⟨fun i ↦ w (emb i), ?_⟩
    rw [← hΦw]
    change Φ (fun j ↦ ∑ i : Fin m, if emb i = j then w (emb i) else 0) = Φ w
    congr 1
    ext j
    have hemb_inj : Function.Injective emb := by
      intro i₁ i₂ h
      have h' : j₀'.succAbove i₁ = j₀'.succAbove i₂ := by
        have := congrArg (Fin.cast hm_eq) h
        simpa [emb] using this
      exact Fin.succAbove_right_injective h'
    by_cases hj : j = j₀
    · rw [hj, hw_j₀]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : emb i ≠ j₀ := by
        intro heq
        have := congrArg (Fin.cast hm_eq) heq
        simp [emb, j₀'] at this
      simp [hne]
    · have hne' : j.cast hm_eq ≠ j₀' := fun heq ↦ hj (by
        have := congrArg (Fin.cast hm_eq.symm) heq
        simpa [j₀'] using this)
      obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hne'
      have hemb_i₀ : emb i₀ = j := by
        ext
        have := congrArg Fin.val hi₀
        simpa [emb] using this
      rw [Finset.sum_eq_single i₀]
      · simp [hemb_i₀]
      · intro i _ hi
        have hne : emb i ≠ j := fun h ↦ hi (hemb_inj (h.trans hemb_i₀.symm))
        simp [hne]
      · intro hnot_mem
        exact absurd (Finset.mem_univ i₀) hnot_mem
  exact ⟨n, ⟨LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩⟩⟩

private lemma auslanderBuchsbaum_aux.{u, v} (n : ℕ) :
    ∀ {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
      (rs : List R), rs.length = n → IsWeaklyRegular M rs →
      Ideal.ofList rs = IsLocalRing.maximalIdeal R →
      ∃ k : ℕ, Nonempty ((Fin k → R) ≃ₗ[R] M) := by
  induction n with
  | zero =>
    intro R _ _ _ M _ _ _ rs hlen _ hgen
    cases rs with
    | nil =>
      have hbot : IsLocalRing.maximalIdeal R = ⊥ := by
        rw [← hgen, Ideal.ofList_nil]
      exact exists_linearEquiv_fin_of_maximalIdeal_eq_bot hbot
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro R _ _ _ M _ _ _ rs hlen hreg hgen
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      have hlen' : rs.length = n := Nat.succ.inj hlen
      have hr_mem : r ∈ IsLocalRing.maximalIdeal R := by
        rw [← hgen]
        exact Ideal.subset_span (List.mem_cons_self)
      have hspan_ne_top : Ideal.span ({r} : Set R) ≠ ⊤ := by
        intro htop
        have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
          have : (1 : R) ∈ Ideal.span ({r} : Set R) := htop.symm ▸ Submodule.mem_top
          exact ((Ideal.span_singleton_le_iff_mem _).mpr hr_mem) this
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
          (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      have hnt : Nontrivial (R ⧸ Ideal.span ({r} : Set R)) :=
        Ideal.Quotient.nontrivial_iff.mpr hspan_ne_top
      have hloc' : IsLocalRing (R ⧸ Ideal.span ({r} : Set R)) :=
        @IsLocalRing.of_surjective' R (R ⧸ Ideal.span ({r} : Set R)) _ _ _ hnt
          (Ideal.Quotient.mk (Ideal.span ({r} : Set R))) Ideal.Quotient.mk_surjective
      have hfin_R : Module.Finite R (QuotSMulTop r M) :=
        Module.Finite.of_surjective (Submodule.mkQ (r • (⊤ : Submodule R M)))
          (Submodule.mkQ_surjective _)
      have hfin_q : Module.Finite (R ⧸ Ideal.span ({r} : Set R)) (QuotSMulTop r M) :=
        Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span ({r} : Set R)) (QuotSMulTop r M)
      obtain ⟨hr_reg, hrs_reg⟩ := (isWeaklyRegular_cons_iff' M r rs).mp hreg
      have hgen_q : Ideal.ofList (rs.map (Ideal.Quotient.mk (Ideal.span ({r} : Set R)))) =
          @IsLocalRing.maximalIdeal (R ⧸ Ideal.span ({r} : Set R)) _ hloc' := by
        rw [← Ideal.map_ofList]
        ext q
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        constructor
        · intro hq
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hq
          rcases hq with ⟨b, hb, hbx⟩
          rw [@IsLocalRing.mem_maximalIdeal (R ⧸ Ideal.span ({r} : Set R)) _ hloc']
          intro hu
          rcases hu with ⟨u, hu⟩
          obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective
            ((u⁻¹ : (R ⧸ Ideal.span ({r} : Set R))ˣ) : R ⧸ Ideal.span ({r} : Set R))
          have hmul : Ideal.Quotient.mk (Ideal.span ({r} : Set R)) (b * c - 1) = 0 := by
            rw [map_sub, map_mul, map_one, hbx, ← hu, hc, Units.mul_inv, sub_self]
          have hdiff : b * c - 1 ∈ Ideal.span ({r} : Set R) :=
            Ideal.Quotient.eq_zero_iff_mem.mp hmul
          have hb_m : b ∈ IsLocalRing.maximalIdeal R := by
            rw [← hgen, Ideal.ofList_cons]
            exact Ideal.mem_sup_right hb
          have hdiff_m : b * c - 1 ∈ IsLocalRing.maximalIdeal R :=
            ((Ideal.span_singleton_le_iff_mem _).mpr hr_mem) hdiff
          have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
            have heq : (1 : R) = b * c - (b * c - 1) := by ring
            rw [heq]
            exact Submodule.sub_mem _ (Ideal.mul_mem_right c _ hb_m) hdiff_m
          exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
            (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        · intro hq
          rw [@IsLocalRing.mem_maximalIdeal (R ⧸ Ideal.span ({r} : Set R)) _ hloc'] at hq
          have hx_m : x ∈ IsLocalRing.maximalIdeal R := by
            rw [IsLocalRing.mem_maximalIdeal]
            intro hux
            exact hq (hux.map (Ideal.Quotient.mk (Ideal.span ({r} : Set R))))
          rw [← hgen, Ideal.ofList_cons, Submodule.mem_sup] at hx_m
          rcases hx_m with ⟨a, ha, b, hb, rfl⟩
          rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
          refine ⟨b, hb, ?_⟩
          rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
      obtain ⟨k, ⟨e⟩⟩ := @ih (R ⧸ Ideal.span ({r} : Set R)) _ hloc' _ (QuotSMulTop r M) _ _
        hfin_q (rs.map (Ideal.Quotient.mk (Ideal.span ({r} : Set R))))
        (by rw [List.length_map, hlen']) hrs_reg hgen_q
      exact ⟨k, exists_linearEquiv_fin_of_quotSMulTop_free hr_mem hr_reg e⟩

/-- **Auslander–Buchsbaum / Serre Freeness Theorem for Maximal-Depth Modules over Regular Local
Rings**: over a Noetherian local ring `(R, 𝔪)`, if `M` is a finitely generated `R`-module and
`rs : List R` is a weakly `M`-regular sequence generating the maximal ideal
(`Ideal.ofList rs = IsLocalRing.maximalIdeal R`), then `M` is a finite free `R`-module
(`∃ k, Nonempty ((Fin k → R) ≃ₗ[R] M)`), with `0 < k` whenever `M` is nontrivial. -/
theorem auslanderBuchsbaum_free_of_isWeaklyRegular_maximalIdeal
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (rs : List R) (hreg : IsWeaklyRegular M rs)
    (hgen : Ideal.ofList rs = IsLocalRing.maximalIdeal R) :
    ∃ k : ℕ, Nonempty ((Fin k → R) ≃ₗ[R] M) ∧ (Nontrivial M → 0 < k) := by
  have hfree : ∃ k : ℕ, Nonempty ((Fin k → R) ≃ₗ[R] M) :=
    auslanderBuchsbaum_aux rs.length rs rfl hreg hgen
  rcases hfree with ⟨k, ⟨e⟩⟩
  refine ⟨k, ⟨e⟩, fun hnt ↦ ?_⟩
  by_contra hk0
  have hk : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hk0)
  subst hk
  have hsub : Subsingleton M := e.symm.toEquiv.subsingleton
  exact (not_subsingleton_iff_nontrivial.mpr hnt) hsub

/-- **Auslander–Buchsbaum freeness for regular sequences generating the maximal ideal**:
if `IsRegular M rs` and `Ideal.ofList rs = IsLocalRing.maximalIdeal R`, then `M` is finite free
of strictly positive rank `0 < k`. -/
theorem auslanderBuchsbaum_free_of_isRegular_maximalIdeal
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (rs : List R) (hreg : IsRegular M rs)
    (hgen : Ideal.ofList rs = IsLocalRing.maximalIdeal R) :
    ∃ k : ℕ, 0 < k ∧ Nonempty ((Fin k → R) ≃ₗ[R] M) := by
  have hnt : Nontrivial M := by
    by_contra hnot
    have hsub : Subsingleton M := not_nontrivial_iff_subsingleton.mp hnot
    have htop : (⊤ : Submodule R M) = Ideal.ofList rs • ⊤ := by
      refine (eq_top_iff.mpr fun x _ ↦ ?_).symm
      have hx0 : x = 0 := @Subsingleton.elim M hsub x 0
      rw [hx0]
      exact Submodule.zero_mem _
    exact hreg.top_ne_smul htop
  obtain ⟨k, he, hpos⟩ := auslanderBuchsbaum_free_of_isWeaklyRegular_maximalIdeal rs
    hreg.toIsWeaklyRegular hgen
  exact ⟨k, hpos hnt, he⟩

end AuslanderBuchsbaumFreeness

/-! ## Section 2: Balanced-Module Local Freeness, Support, and `R = 𝕋` / `R^red ≃ 𝕋^red` -/

section SupportAndREqT

/-- The **Hecke quotient** `𝕋 := R ⧸ Module.annihilator R M` of a commutative ring `R` acting on
a module `M`. -/
abbrev heckeQuotient (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Type _ :=
  R ⧸ Module.annihilator R M

/-- The canonical surjection `R →+* heckeQuotient R M`. -/
def heckeQuotientMk (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    R →+* heckeQuotient R M :=
  Ideal.Quotient.mk (Module.annihilator R M)

/-- The kernel of `heckeQuotientMk R M` is `Module.annihilator R M`. -/
@[simp]
lemma ker_heckeQuotientMk (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    RingHom.ker (heckeQuotientMk R M) = Module.annihilator R M :=
  Ideal.mk_ker

/-- `heckeQuotientMk R M` is surjective. -/
lemma heckeQuotientMk_surjective (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Function.Surjective (heckeQuotientMk R M) :=
  Ideal.Quotient.mk_surjective

/-- Characterization of faithfulness (`Module.annihilator R M = ⊥`). -/
lemma module_annihilator_eq_bot_iff (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Module.annihilator R M = ⊥ ↔ ∀ r : R, (∀ m : M, r • m = 0) → r = 0 := by
  rw [eq_bot_iff]
  constructor
  · intro h r hr
    exact (Submodule.mem_bot R).mp (h (Module.mem_annihilator.mpr hr))
  · intro h r hr
    rw [Submodule.mem_bot]
    exact h r (Module.mem_annihilator.mp hr)

/-- **`R = 𝕋` for a faithful module**: if `Module.annihilator R M = ⊥`, then `heckeQuotientMk R M`
is a ring isomorphism `R ≃+* heckeQuotient R M`. -/
noncomputable def ringEquivHeckeQuotientOfFaithful (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] (hfaith : Module.annihilator R M = ⊥) :
    R ≃+* heckeQuotient R M :=
  RingEquiv.ofBijective (heckeQuotientMk R M)
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (by rw [ker_heckeQuotientMk, hfaith]),
      heckeQuotientMk_surjective R M⟩

/-- Evaluating `ringEquivHeckeQuotientOfFaithful` recovers `heckeQuotientMk`. -/
@[simp]
lemma ringEquivHeckeQuotientOfFaithful_apply (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] (hfaith : Module.annihilator R M = ⊥) (r : R) :
    ringEquivHeckeQuotientOfFaithful R M hfaith r = heckeQuotientMk R M r := by
  rfl

/-- **Diamond–Fujiwara / Taylor–Wiles–Kisin Balanced-Module Local Freeness and `R = 𝕋`**:
Let `S` be a commutative ring, `R` an `S`-algebra that is finite free of rank `k` over `S`, and
`M` an `R`-module (compatible with `S`) that is finite free of rank `r` over `S`. If `M` is
generated over `R` by `m` elements (via a surjective `R`-linear map `Φ : (Fin m → R) →ₗ[R] M`)
with balanced rank `m * k = r`, then:
1. `Φ` is an `R`-linear isomorphism (`(Fin m → R) ≃ₗ[R] M`), so `M` is **free of rank `m` over
   `R`**;
2. Whenever `0 < m`, `M` is faithful over `R` (`Module.annihilator R M = ⊥`), and
   `heckeQuotientMk R M` is a ring isomorphism `R ≃+* heckeQuotient R M` (`R = 𝕋`). -/
theorem free_and_r_eq_t_of_balanced_generators {S R M : Type*} [CommRing S] [CommRing R]
    [Algebra S R] [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    {k r m : ℕ} (eR : (Fin k → S) ≃ₗ[S] R) (eM : (Fin r → S) ≃ₗ[S] M)
    (Φ : (Fin m → R) →ₗ[R] M) (hΦ_surj : Function.Surjective Φ) (hbal : m * k = r) :
    Function.Bijective Φ ∧
    Nonempty ((Fin m → R) ≃ₗ[R] M) ∧
    (0 < m → Module.annihilator R M = ⊥ ∧ Nonempty (R ≃+* heckeQuotient R M)) := by
  let eFin : (Fin m × Fin k) ≃ Fin r := finProdFinEquiv.trans (finCongr hbal)
  let eProd : (Fin m → R) ≃ₗ[S] (Fin r → S) :=
    { toFun := fun v i ↦ eR.symm (v (eFin.symm i).1) (eFin.symm i).2
      invFun := fun w j ↦ eR (fun l ↦ w (eFin (j, l)))
      map_add' := fun u v ↦ by
        ext i; simp only [Pi.add_apply, map_add]
      map_smul' := fun s u ↦ by
        ext i; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
      left_inv := fun v ↦ by
        ext j
        dsimp only
        have h : (fun l : Fin k ↦ eR.symm (v (eFin.symm (eFin (j, l))).1)
            (eFin.symm (eFin (j, l))).2) = eR.symm (v j) := by
          ext l; simp
        rw [h, eR.apply_symm_apply]
      right_inv := fun w ↦ by
        ext i
        dsimp only
        have h : eR.symm (eR (fun l ↦ w (eFin ((eFin.symm i).1, l)))) =
            fun l ↦ w (eFin ((eFin.symm i).1, l)) := eR.symm_apply_apply _
        rw [h]
        simp }
  let endo : (Fin r → S) →ₗ[S] (Fin r → S) :=
    eM.symm.toLinearMap.comp ((Φ.restrictScalars S).comp eProd.symm.toLinearMap)
  have hendo_surj : Function.Surjective endo :=
    eM.symm.surjective.comp (hΦ_surj.comp eProd.symm.surjective)
  have hendo_inj : Function.Injective endo :=
    OrzechProperty.injective_of_surjective_endomorphism endo hendo_surj
  have hΦ_inj : Function.Injective Φ := by
    intro u v huv
    have heq : endo (eProd u) = endo (eProd v) := by
      dsimp only [endo]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        LinearMap.coe_restrictScalars, huv]
    exact eProd.injective (hendo_inj heq)
  have hbij : Function.Bijective Φ := ⟨hΦ_inj, hΦ_surj⟩
  let eqv : (Fin m → R) ≃ₗ[R] M := LinearEquiv.ofBijective Φ hbij
  refine ⟨hbij, ⟨eqv⟩, fun hm ↦ ?_⟩
  have hfaith : Module.annihilator R M = ⊥ := by
    rw [module_annihilator_eq_bot_iff]
    intro a ha
    let i₀ : Fin m := ⟨0, hm⟩
    have h0 : a • eqv (Pi.single i₀ 1) = 0 := ha (eqv (Pi.single i₀ 1))
    rw [← map_smul] at h0
    have hvec0 : a • (Pi.single i₀ (1 : R) : Fin m → R) = 0 :=
      eqv.injective (h0.trans (map_zero eqv).symm)
    have hi₀ := congrFun hvec0 i₀
    simpa [Pi.single_apply] using hi₀
  exact ⟨hfaith, ⟨ringEquivHeckeQuotientOfFaithful R M hfaith⟩⟩

/-- **Taylor's "Avoiding `R = 𝕋`" Nilradical Theorem (`R^red ≃ 𝕋^red`)**:
Let `M` be a finitely generated `R`-module whose Zariski support `Module.support R M` contains
every minimal prime `𝔭 ∈ minimalPrimes R` (every irreducible component of `Spec R`). Then:
1. `Module.annihilator R M ≤ nilradical R`, so every element annihilating `M` is nilpotent;
2. The induced map on reduced quotients
   `(R ⧸ nilradical R) ≃+* (heckeQuotient R M ⧸ nilradical (heckeQuotient R M))` is a ring
   isomorphism (`R^red ≃+* 𝕋^red`). -/
theorem taylor_nilradical_of_minimalPrimes_support {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M]
    (hsupp : ∀ 𝔭 : PrimeSpectrum R, 𝔭.asIdeal ∈ minimalPrimes R → 𝔭 ∈ Module.support R M) :
    Module.annihilator R M ≤ nilradical R ∧
    (∀ a ∈ Module.annihilator R M, IsNilpotent a) ∧
    Nonempty ((R ⧸ nilradical R) ≃+* (heckeQuotient R M ⧸ nilradical (heckeQuotient R M))) := by
  have hann_le : Module.annihilator R M ≤ nilradical R := by
    have hsInf : nilradical R = sInf (minimalPrimes R) := by
      rw [Ideal.sInf_minimalPrimes]
      ext x
      simp [Ideal.mem_radical_iff, mem_nilradical]
      rfl
    rw [hsInf, le_sInf_iff]
    intro I hI
    let 𝔭 : PrimeSpectrum R := ⟨I, hI.isPrime⟩
    exact (Module.mem_support_iff_of_finite (p := 𝔭) (M := M)).mp (hsupp 𝔭 hI)
  have hnil : ∀ a ∈ Module.annihilator R M, IsNilpotent a :=
    fun a ha ↦ hann_le ha
  let π_red : R →+* (heckeQuotient R M ⧸ nilradical (heckeQuotient R M)) :=
    (Ideal.Quotient.mk (nilradical (heckeQuotient R M))).comp (heckeQuotientMk R M)
  have hπ_surj : Function.Surjective π_red :=
    Ideal.Quotient.mk_surjective.comp (heckeQuotientMk_surjective R M)
  have hπ_ker : RingHom.ker π_red = nilradical R := by
    ext r
    simp only [RingHom.mem_ker, π_red, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      mem_nilradical]
    constructor
    · rintro ⟨n, hn⟩
      have hpow_ann : r ^ n ∈ Module.annihilator R M := by
        rw [← map_pow] at hn
        exact Ideal.Quotient.eq_zero_iff_mem.mp hn
      rcases hnil (r ^ n) hpow_ann with ⟨m, hm⟩
      exact ⟨n * m, by rw [pow_mul, hm]⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [← map_pow, hn, map_zero]⟩
  let eqv_red : (R ⧸ nilradical R) ≃+* (heckeQuotient R M ⧸ nilradical (heckeQuotient R M)) :=
    (Ideal.quotientEquivAlgOfEq ℤ hπ_ker.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective hπ_surj)
  exact ⟨hann_le, hnil, ⟨eqv_red⟩⟩

/-- **Unique Factorization of Reduced Points through the Hecke Quotient**:
Under the minimal-prime support hypothesis of `taylor_nilradical_of_minimalPrimes_support`, every
ring homomorphism `x : R →+* L` into a reduced commutative ring `L` (`[IsReduced L]`) factors
uniquely through `heckeQuotientMk R M : R →+* heckeQuotient R M`. -/
theorem existsUnique_factor_through_heckeQuotient_of_minimalPrimes_support {R M L : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [CommRing L] [IsReduced L]
    (hsupp : ∀ 𝔭 : PrimeSpectrum R, 𝔭.asIdeal ∈ minimalPrimes R → 𝔭 ∈ Module.support R M)
    (x : R →+* L) :
    ∃! y : heckeQuotient R M →+* L, y.comp (heckeQuotientMk R M) = x := by
  have hnil := (taylor_nilradical_of_minimalPrimes_support hsupp).2.1
  have hker : ∀ a ∈ Module.annihilator R M, x a = 0 := fun a ha ↦
    ((hnil a ha).map x).eq_zero
  let y : heckeQuotient R M →+* L := Ideal.Quotient.lift (Module.annihilator R M) x hker
  refine ⟨y, ?_, fun y' hy' ↦ ?_⟩
  · ext r; rfl
  · ext r
    exact congrFun (congrArg DFunLike.coe hy') r

/-- **Combined Patched Hecke Module Freeness and Reduced `R^red = 𝕋^red` Theorem** (Taylor–Wiles–
Kisin / Taylor / Thorne):
Let `S_∞` be a Noetherian local ring, `R_∞` a commutative ring, and `M_∞` an `S_∞`- and
`R_∞`-module that is finitely generated over both `S_∞` and `R_∞`. If:
1. `rs : List S_∞` is an `M_∞`-regular sequence generating `IsLocalRing.maximalIdeal S_∞`
   (Auslander–Buchsbaum depth matching `depth_{S_∞}(M_∞) = dim(S_∞)`), and
2. `Module.support R_∞ M_∞` contains every minimal prime of `R_∞`,
then `M_∞` is a finite free `S_∞`-module of strictly positive rank `0 < k`,
`Module.annihilator R_∞ M_∞ ≤ nilradical R_∞`, every ring homomorphism `x : R_∞ →+* L` into a
reduced ring `L` factors uniquely through `heckeQuotient R_∞ M_∞`, and
`(R_∞ ⧸ nilradical R_∞) ≃+* (heckeQuotient R_∞ M_∞ ⧸ nilradical (heckeQuotient R_∞ M_∞))`. -/
theorem patched_hecke_module_freeness_and_reduced_r_eq_t {S_inf R_inf M_inf L : Type*}
    [CommRing S_inf] [IsLocalRing S_inf] [IsNoetherianRing S_inf]
    [CommRing R_inf] [AddCommGroup M_inf] [Module S_inf M_inf] [Module.Finite S_inf M_inf]
    [Module R_inf M_inf] [Module.Finite R_inf M_inf]
    [CommRing L] [IsReduced L]
    (rs : List S_inf) (hreg : IsRegular M_inf rs)
    (hgen : Ideal.ofList rs = IsLocalRing.maximalIdeal S_inf)
    (hsupp : ∀ 𝔭 : PrimeSpectrum R_inf, 𝔭.asIdeal ∈ minimalPrimes R_inf →
      𝔭 ∈ Module.support R_inf M_inf)
    (x : R_inf →+* L) :
    (∃ k : ℕ, 0 < k ∧ Nonempty ((Fin k → S_inf) ≃ₗ[S_inf] M_inf)) ∧
    Module.annihilator R_inf M_inf ≤ nilradical R_inf ∧
    (∃! y : heckeQuotient R_inf M_inf →+* L, y.comp (heckeQuotientMk R_inf M_inf) = x) ∧
    Nonempty ((R_inf ⧸ nilradical R_inf) ≃+*
      (heckeQuotient R_inf M_inf ⧸ nilradical (heckeQuotient R_inf M_inf))) := by
  have hab := auslanderBuchsbaum_free_of_isRegular_maximalIdeal rs hreg hgen
  have htay := taylor_nilradical_of_minimalPrimes_support hsupp
  have hfac := existsUnique_factor_through_heckeQuotient_of_minimalPrimes_support hsupp x
  exact ⟨hab, htay.1, hfac, htay.2.2⟩

end SupportAndREqT

/-! ## Section 3: Concrete Non-Vacuity Witnesses -/

private lemma witness_auslander_zmod (p : ℕ) [Fact p.Prime] :
    ∃ k : ℕ, 0 < k ∧ Nonempty ((Fin k → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p)) := by
  have hgen : Ideal.ofList ([] : List (ZMod p)) = IsLocalRing.maximalIdeal (ZMod p) := by
    rw [Ideal.ofList_nil, IsLocalRing.maximalIdeal_eq_bot]
  have hreg : IsRegular (Fin 2 → ZMod p) ([] : List (ZMod p)) := by
    refine ⟨IsWeaklyRegular.nil (ZMod p) (Fin 2 → ZMod p), ?_⟩
    rw [Ideal.ofList_nil, Submodule.bot_smul]
    exact top_ne_bot
  exact auslanderBuchsbaum_free_of_isRegular_maximalIdeal [] hreg hgen

private example :
    (∃ k : ℕ, 0 < k ∧ Nonempty ((Fin k → ZMod 5) ≃ₗ[ZMod 5] (Fin 2 → ZMod 5))) ∧
    (Nonempty ((Fin 2 → (ℤ × ℤ)) ≃ₗ[ℤ × ℤ] (Fin 2 → (ℤ × ℤ))) ∧
      Module.annihilator (ℤ × ℤ) (Fin 2 → (ℤ × ℤ)) = ⊥ ∧
      Nonempty ((ℤ × ℤ) ≃+* heckeQuotient (ℤ × ℤ) (Fin 2 → (ℤ × ℤ)))) ∧
    (let R := Polynomial ℚ ⧸ Ideal.span ({(Polynomial.X : Polynomial ℚ) ^ 2} : Set (Polynomial ℚ))
      let M := R ⧸ Ideal.span ({Ideal.Quotient.mk _ (Polynomial.X : Polynomial ℚ)} : Set R)
      Module.annihilator R M ≠ ⊥ ∧
      Module.annihilator R M ≤ nilradical R ∧
      Nonempty ((R ⧸ nilradical R) ≃+* (heckeQuotient R M ⧸ nilradical (heckeQuotient R M)))) := by
  have h1 := @witness_auslander_zmod 5 ⟨by decide⟩
  let eR : (Fin 2 → ℤ) ≃ₗ[ℤ] (ℤ × ℤ) :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun p ↦ ![p.1, p.2]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  let eM : (Fin 4 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ × ℤ) :=
    { toFun := fun v i ↦ if i = 0 then (v 0, v 1) else (v 2, v 3)
      invFun := fun w ↦ ![(w 0).1, (w 0).2, (w 1).1, (w 1).2]
      map_add' := fun _ _ ↦ by ext i <;> fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i <;> fin_cases i <;> rfl
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun w ↦ by ext i <;> fin_cases i <;> rfl }
  have hbal := free_and_r_eq_t_of_balanced_generators eR eM
    (LinearMap.id : (Fin 2 → ℤ × ℤ) →ₗ[ℤ × ℤ] (Fin 2 → ℤ × ℤ)) Function.surjective_id
    (by decide : 2 * 2 = 4)
  have h2 : Nonempty ((Fin 2 → (ℤ × ℤ)) ≃ₗ[ℤ × ℤ] (Fin 2 → (ℤ × ℤ))) ∧
      Module.annihilator (ℤ × ℤ) (Fin 2 → (ℤ × ℤ)) = ⊥ ∧
      Nonempty ((ℤ × ℤ) ≃+* heckeQuotient (ℤ × ℤ) (Fin 2 → (ℤ × ℤ))) :=
    ⟨hbal.2.1, (hbal.2.2 (by decide)).1, (hbal.2.2 (by decide)).2⟩
  refine ⟨h1, h2, ?_⟩
  intro R M
  let x : R := Ideal.Quotient.mk _ (Polynomial.X : Polynomial ℚ)
  have hx_sq : x ^ 2 = 0 := by
    change Ideal.Quotient.mk _ ((Polynomial.X : Polynomial ℚ) ^ 2) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hx_ne : x ≠ 0 := by
    intro h0
    have hdvd : (Polynomial.X : Polynomial ℚ) ^ 2 ∣ Polynomial.X :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
    simp at hdeg
  have hx_ann : x ∈ Module.annihilator R M := by
    rw [Module.mem_annihilator]
    intro m
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
    change Ideal.Quotient.mk (Ideal.span ({x} : Set R)) (x * r) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r _ (Ideal.subset_span rfl))
  have hann_ne : Module.annihilator R M ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hx_ann
    exact hx_ne hx_ann
  have hsupp : ∀ 𝔭 : PrimeSpectrum R, 𝔭.asIdeal ∈ minimalPrimes R → 𝔭 ∈ Module.support R M := by
    intro 𝔭 _
    rw [Module.mem_support_iff_of_finite]
    intro a ha
    have ha_mem : a ∈ Ideal.span ({x} : Set R) := by
      have h1 : a • (Ideal.Quotient.mk (Ideal.span ({x} : Set R)) (1 : R)) = 0 :=
        Module.mem_annihilator.mp ha _
      change Ideal.Quotient.mk (Ideal.span ({x} : Set R)) (a * 1) = 0 at h1
      rw [mul_one] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    rcases Ideal.mem_span_singleton.mp ha_mem with ⟨b, rfl⟩
    have hxp : x ∈ 𝔭.asIdeal := by
      have hsq : x * x ∈ 𝔭.asIdeal := by
        rw [← sq, hx_sq]
        exact 𝔭.asIdeal.zero_mem
      exact (𝔭.isPrime.mem_or_mem hsq).elim id id
    exact Ideal.mul_mem_right b _ hxp
  have htay := taylor_nilradical_of_minimalPrimes_support hsupp
  exact ⟨hann_ne, htay.1, htay.2.2⟩

end PaperLib.HeckeModuleFreeness
