module

public import PaperLib.RingTheory.MvPolynomial.TriangularChain.Squarefree
public import Mathlib.Basic.Complex.Basic

import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import PaperLib.RingTheory.Nullstellensatz.Rabinowitsch

/-!
# Prime-Ideal Triangularization and Polynomial Triangular Decomposition

This module proves that every prime ideal of `MvPolynomial (Fin n) k` over a field `k` is the
saturated ideal `satIdeal T` of a regular chain `T` (and of a squarefree regular chain when
`[CharZero k]`), defines `PaperLib.MvPolynomial.IsTriangularDecomposition`, and proves existence
of finite triangular decompositions
`zeroLocus K (Ideal.span F) = ⋃ T ∈ 𝒯, quasiComponent K T` via minimal primes and Noetherian
induction.

## Main declarations

* `PaperLib.MvPolynomial.exists_isRegularChain_satIdeal_eq_of_isPrime`: every prime ideal of
  `MvPolynomial (Fin n) k` over a field `k` equals `satIdeal T` for a regular chain `T`.
* `PaperLib.MvPolynomial.exists_isSquarefreeChain_satIdeal_eq_of_isPrime`: over a field `k` of
  characteristic zero, every prime ideal of `MvPolynomial (Fin n) k` equals `satIdeal T` for a
  squarefree regular chain `T`.
* `PaperLib.MvPolynomial.IsTriangularDecomposition`,
  `PaperLib.MvPolynomial.isTriangularDecomposition_def`,
  `PaperLib.MvPolynomial.isTriangularDecomposition_iff`,
  `PaperLib.MvPolynomial.IsTriangularDecomposition.nonempty_zeroLocus_iff_nonempty`: triangular
  decompositions of finite polynomial systems and nonemptiness criterion over algebraically closed
  extensions.
* `PaperLib.MvPolynomial.exists_isTriangularDecomposition`,
  `PaperLib.MvPolynomial.exists_isSquarefreeChain_triangularDecomposition`: unconditional existence
  of finite (and in characteristic zero, squarefree) triangular decompositions of affine zero loci.
* `PaperLib.MvPolynomial.isTriangularDecomposition_witness_fin_two_rat`: concrete rational
  triangular decomposition witness on `Fin 2`.
-/

public section

noncomputable section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Prime-ideal triangularization by inductive variable elimination -/

section PrimeChain

private lemma coeff_range_sum_C_mul_X_pow_decomp {R : Type*} [CommRing R] (f : ℕ → R)
    (d i : ℕ) :
    (∑ j ∈ Finset.range (d + 1), Polynomial.C (f j) * Polynomial.X ^ j).coeff i =
      if i ≤ d then f i else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp

private lemma exists_C_mul_eq_map_fractionRing_decomp {D : Type*} [CommRing D] [IsDomain D]
    (F : Polynomial (FractionRing D)) :
    ∃ (s : D) (F_D : Polynomial D), s ≠ 0 ∧ F_D.natDegree ≤ F.natDegree ∧
      Polynomial.C (algebraMap D (FractionRing D) s) * F =
        F_D.map (algebraMap D (FractionRing D)) := by
  classical
  let L := FractionRing D
  obtain ⟨⟨s, hs⟩, hmul⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors D)
    (Finset.range (F.natDegree + 1)) F.coeff
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hex : ∀ i : ℕ, ∃ c : D,
      (i ≤ F.natDegree → algebraMap D L c = algebraMap D L s * F.coeff i) ∧
      (F.natDegree < i → c = 0) := by
    intro i
    by_cases hi : i ≤ F.natDegree
    · obtain ⟨c, hc⟩ := hmul i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      refine ⟨c, fun _ ↦ ?_, fun hlt ↦ absurd hi (not_le_of_gt hlt)⟩
      simpa [Algebra.smul_def] using hc
    · exact ⟨0, fun hle ↦ absurd hle hi, fun _ ↦ rfl⟩
  choose c hc_le hc_gt using hex
  let F_D : Polynomial D :=
    ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i
  refine ⟨s, F_D, hs0, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  · ext i
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, coeff_range_sum_C_mul_X_pow_decomp]
    split_ifs with hi
    · exact (hc_le i hi).symm
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi), mul_zero, map_zero]

private lemma exists_lift_polynomial_quotient_decomp {A : Type*} [CommRing A] (P : Ideal A)
    (F : Polynomial (A ⧸ P)) :
    ∃ F₀ : Polynomial A, F₀.natDegree ≤ F.natDegree ∧ F₀.map (Ideal.Quotient.mk P) = F := by
  classical
  have hmem : ∀ i : ℕ, ∃ a : A, Ideal.Quotient.mk P a = F.coeff i :=
    fun i ↦ Ideal.Quotient.mk_surjective (F.coeff i)
  choose a ha using hmem
  let F₀ : Polynomial A :=
    ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.C (a i) * Polynomial.X ^ i
  refine ⟨F₀, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  · ext i
    rw [Polynomial.coeff_map, coeff_range_sum_C_mul_X_pow_decomp]
    split_ifs with hi
    · exact ha i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi), map_zero]

private lemma exists_lift_arbitrary_polynomial {k : Type*} [Field k] {m : ℕ}
    {P₀ : Ideal (MvPolynomial (Fin m) k)} (hP₀ : P₀.IsPrime)
    (F : Polynomial (FractionRing (MvPolynomial (Fin m) k ⧸ P₀))) :
    ∃ (d₀ : MvPolynomial (Fin m) k) (q : MvPolynomial (Fin (m + 1)) k),
      d₀ ∉ P₀ ∧
      Polynomial.C ((algebraMap _ _).comp (Ideal.Quotient.mk P₀) d₀) * F =
        ((finSuccEquiv' k (Fin.last m) q).map
          ((algebraMap _ _).comp (Ideal.Quotient.mk P₀))) := by
  let D := MvPolynomial (Fin m) k ⧸ P₀
  have _ : IsDomain D := Ideal.Quotient.isDomain P₀
  let L := FractionRing D
  let mkP : MvPolynomial (Fin m) k →+* D := Ideal.Quotient.mk P₀
  let π : MvPolynomial (Fin m) k →+* L := (algebraMap D L).comp mkP
  obtain ⟨s, F_D, hs0, -, hF_D⟩ := exists_C_mul_eq_map_fractionRing_decomp F
  obtain ⟨d₀, hd₀⟩ := Ideal.Quotient.mk_surjective s
  have hd₀_notMem : d₀ ∉ P₀ := fun hmem ↦ hs0 (hd₀ ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  obtain ⟨Q₀, -, hQ₀⟩ := exists_lift_polynomial_quotient_decomp P₀ F_D
  refine ⟨d₀, (finSuccEquiv' k (Fin.last m)).symm Q₀, hd₀_notMem, ?_⟩
  rw [AlgEquiv.apply_symm_apply]
  change Polynomial.C (π d₀) * F = Q₀.map ((algebraMap D L).comp mkP)
  have hpi_d : π d₀ = algebraMap D L s := by simp [π, mkP, hd₀]
  rw [hpi_d, hF_D, ← Polynomial.map_map, hQ₀]

private lemma exists_lift_of_mem_map_fraction {k : Type*} [Field k] {m : ℕ}
    {P : Ideal (MvPolynomial (Fin (m + 1)) k)} (hP : P.IsPrime) :
    let P₀ := P.comap (rename (Fin.castSucc : Fin m → Fin (m + 1))).toRingHom
    let _ : P₀.IsPrime := Ideal.IsPrime.comap _
    let _ : IsDomain (MvPolynomial (Fin m) k ⧸ P₀) := Ideal.Quotient.isDomain P₀
    let π := (algebraMap (MvPolynomial (Fin m) k ⧸ P₀)
      (FractionRing (MvPolynomial (Fin m) k ⧸ P₀))).comp (Ideal.Quotient.mk P₀)
    let φ := (Polynomial.mapRingHom π).comp (finSuccEquiv' k (Fin.last m)).toRingHom
    ∀ F ∈ P.map φ,
      ∃ (d₀ : MvPolynomial (Fin m) k) (q : MvPolynomial (Fin (m + 1)) k),
        d₀ ∉ P₀ ∧ q ∈ P ∧ Polynomial.C (π d₀) * F = φ q := by
  intro P₀ hP₀_prime hD_dom π φ F hF
  rw [Ideal.map] at hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hqP, rfl⟩ := hx
    refine ⟨1, q, ?_, hqP, ?_⟩
    · rw [← Ideal.ne_top_iff_one]
      exact hP₀_prime.ne_top
    · simp
  | zero =>
    refine ⟨1, 0, ?_, P.zero_mem, by simp⟩
    rw [← Ideal.ne_top_iff_one]
    exact hP₀_prime.ne_top
  | add x y _ _ ihx ihy =>
    obtain ⟨d₁, q₁, hd₁, hq₁, heq₁⟩ := ihx
    obtain ⟨d₂, q₂, hd₂, hq₂, heq₂⟩ := ihy
    refine ⟨d₁ * d₂, rename Fin.castSucc d₂ * q₁ + rename Fin.castSucc d₁ * q₂,
      fun h ↦ (hP₀_prime.mem_or_mem h).elim hd₁ hd₂,
      P.add_mem (P.mul_mem_left _ hq₁) (P.mul_mem_left _ hq₂), ?_⟩
    have hren (d : MvPolynomial (Fin m) k) : φ (rename Fin.castSucc d) = Polynomial.C (π d) := by
      have hsucc : (Fin.castSucc : Fin m → Fin (m + 1)) = Fin.succAbove (Fin.last m) :=
        Fin.succAbove_last.symm
      change Polynomial.map π (finSuccEquiv' k (Fin.last m) (rename Fin.castSucc d)) =
        Polynomial.C (π d)
      rw [hsucc, finSuccEquiv'_rename_succAbove, Polynomial.map_C]
    rw [map_add φ, map_mul φ, map_mul φ, hren d₂, hren d₁, ← heq₁, ← heq₂, map_mul π,
      Polynomial.C_mul]
    ring
  | smul a x _ ihx =>
    obtain ⟨d₁, q₁, hd₁, hq₁, heq₁⟩ := ihx
    obtain ⟨d₂, b, hd₂, heq₂⟩ := exists_lift_arbitrary_polynomial hP₀_prime a
    refine ⟨d₂ * d₁, b * q₁, fun h ↦ (hP₀_prime.mem_or_mem h).elim hd₂ hd₁,
      P.mul_mem_left _ hq₁, ?_⟩
    have hphi_b : φ b = Polynomial.C (π d₂) * a := heq₂.symm
    rw [smul_eq_mul, map_mul φ, hphi_b, map_mul π, Polynomial.C_mul]
    calc
      Polynomial.C (π d₂) * Polynomial.C (π d₁) * (a * x)
        = (Polynomial.C (π d₂) * a) * (Polynomial.C (π d₁) * x) := by ring
      _ = (Polynomial.C (π d₂) * a) * φ q₁ := by rw [heq₁]

private lemma exists_chain_satIdeal_eq_of_isPrime_aux {k : Type*} [Field k] (sq : Bool)
    (hsq : sq = true → CharZero k) :
    ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) k)), P.IsPrime →
      ∃ T : Finset (MvPolynomial (Fin n) k),
        (if sq then IsSquarefreeChain T else IsRegularChain T) ∧ satIdeal T = P := by
  classical
  intro n
  induction n with
  | zero =>
    intro P hP
    refine ⟨∅, ?_, ?_⟩
    · cases sq <;> simp
    · rw [satIdeal_empty]
      ext p
      refine ⟨fun hp ↦ by rw [Ideal.mem_bot.mp hp]; exact P.zero_mem, fun hp ↦ ?_⟩
      rw [Ideal.mem_bot]
      by_contra hp0
      have hp_eq : p = C (p.coeff 0) := by
        ext d
        obtain rfl : d = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
        simp
      have hc0 : p.coeff 0 ≠ 0 := fun h ↦ hp0 (by rw [hp_eq, h, map_zero])
      have h1 : (1 : MvPolynomial (Fin 0) k) ∈ P := by
        have hm : C (p.coeff 0)⁻¹ * C (p.coeff 0) ∈ P :=
          hp_eq ▸ P.mul_mem_left (C (p.coeff 0)⁻¹) hp
        rwa [← map_mul, inv_mul_cancel₀ hc0, map_one] at hm
      exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1)
  | succ m ih =>
    intro P hP
    let v : Fin (m + 1) := Fin.last m
    let ι : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin (m + 1)) k := rename Fin.castSucc
    let P₀ : Ideal (MvPolynomial (Fin m) k) := P.comap ι.toRingHom
    have hP₀_prime : P₀.IsPrime := hP.comap _
    obtain ⟨T₀, hT₀_chain, hT₀_sat⟩ := ih P₀ hP₀_prime
    have hT₀_rc : IsRegularChain T₀ := by
      cases sq
      · exact hT₀_chain
      · exact hT₀_chain.isRegularChain
    let T' : Finset (MvPolynomial (Fin (m + 1)) k) := T₀.image ι
    have hsucc_eq : (Fin.castSucc : Fin m → Fin (m + 1)) = Fin.succAbove v :=
      Fin.succAbove_last.symm
    have hT'_chain : if sq then IsSquarefreeChain T' else IsRegularChain T' := by
      cases sq
      · change IsRegularChain (T₀.image (rename Fin.castSucc))
        exact hT₀_chain.rename_castSucc
      · change IsSquarefreeChain (T₀.image (rename Fin.castSucc))
        exact hT₀_chain.rename_castSucc
    have hT'_sat_iff : ∀ q, q ∈ satIdeal T' ↔ ∀ i, (finSuccEquiv' k v q).coeff i ∈ P₀ := by
      intro q
      change q ∈ satIdeal (T₀.image (rename Fin.castSucc)) ↔ _
      rw [hsucc_eq, mem_satIdeal_image_rename_succAbove_iff, hT₀_sat]
    have hT'_sub_P : (T' : Set (MvPolynomial (Fin (m + 1)) k)) ⊆ P := by
      intro s hs
      obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp hs
      have hmem₀ : t₀ ∈ P₀ := hT₀_sat ▸ span_le_satIdeal T₀ (Ideal.subset_span ht₀)
      exact hmem₀
    have hinit'_notP : initProd T' ∉ P := by
      intro hmem
      have heq : initProd T' = ι (initProd T₀) :=
        initProd_image_rename_of_strictMono Fin.strictMono_castSucc T₀
      rw [heq] at hmem
      have hmem₀ : initProd T₀ ∈ P₀ := hmem
      rw [← hT₀_sat] at hmem₀
      exact (isRegularMod_initProd_satIdeal hT₀_rc.satIdeal_ne_top).notMem hmem₀
    have hT'_sat_le : satIdeal T' ≤ P := by
      intro q hq
      obtain ⟨e, he⟩ := mem_satIdeal_iff.mp hq
      have hspan_le : Ideal.span (T' : Set _) ≤ P := Ideal.span_le.mpr hT'_sub_P
      have hpow_notP : initProd T' ^ e ∉ P := fun h ↦ hinit'_notP (hP.mem_of_pow_mem e h)
      exact (hP.mem_or_mem (hspan_le he)).resolve_left hpow_notP
    by_cases hP_le : P ≤ satIdeal T'
    · exact ⟨T', hT'_chain, le_antisymm hT'_sat_le hP_le⟩
    · obtain ⟨p_wit, hp_wit_P, hp_wit_not⟩ := IsConcreteLE.not_le_iff_exists.mp hP_le
      let D := MvPolynomial (Fin m) k ⧸ P₀
      have _ : IsDomain D := Ideal.Quotient.isDomain P₀
      let L := FractionRing D
      let π : MvPolynomial (Fin m) k →+* L := (algebraMap D L).comp (Ideal.Quotient.mk P₀)
      let φ : MvPolynomial (Fin (m + 1)) k →+* Polynomial L :=
        (Polynomial.mapRingHom π).comp (finSuccEquiv' k v).toRingHom
      have hπ_zero_iff : ∀ x, π x = 0 ↔ x ∈ P₀ := fun x ↦ by
        simp only [π, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective D L)]
        exact Ideal.Quotient.eq_zero_iff_mem
      have hker_phi : RingHom.ker φ = satIdeal T' := by
        ext q
        rw [RingHom.mem_ker, hT'_sat_iff q, AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
        refine forall_congr' fun i ↦ ?_
        change (Polynomial.map π (finSuccEquiv' k v q)).coeff i = 0 ↔ _
        rw [Polynomial.coeff_map, hπ_zero_iff]
      have hker_le_P : RingHom.ker φ ≤ P := hker_phi ▸ hT'_sat_le
      let P_L : Ideal (Polynomial L) := P.map φ
      have hι (d : MvPolynomial (Fin m) k) : φ (ι d) = Polynomial.C (π d) := by
        change Polynomial.map π (finSuccEquiv' k v (rename Fin.castSucc d)) = Polynomial.C (π d)
        rw [hsucc_eq, finSuccEquiv'_rename_succAbove, Polynomial.map_C]
      have hP_L_ne_top : P_L ≠ ⊤ := by
        intro htop
        have h1 : (1 : Polynomial L) ∈ P_L := htop ▸ Submodule.mem_top
        obtain ⟨d₀, q, hd₀, hqP, hmul⟩ := exists_lift_of_mem_map_fraction hP 1 h1
        have hmul' : Polynomial.C (π d₀) * 1 = φ q := hmul
        have hdiff : ι d₀ - q ∈ RingHom.ker φ := by
          rw [RingHom.mem_ker, map_sub, hι d₀, ← hmul', mul_one, sub_self]
        have hd₀_P : ι d₀ ∈ P := by
          have hsub := hker_le_P hdiff
          simpa only [sub_add_cancel] using P.add_mem hsub hqP
        exact hd₀ hd₀_P
      have hP_L_ne_bot : P_L ≠ ⊥ := by
        intro hbot
        have hmem : φ p_wit ∈ P_L := Ideal.mem_map_of_mem φ hp_wit_P
        rw [hbot, Ideal.mem_bot, ← RingHom.mem_ker, hker_phi] at hmem
        exact hp_wit_not hmem
      have hP_L_prime : P_L.IsPrime := by
        refine ⟨hP_L_ne_top, fun {F₁ F₂} hmul ↦ ?_⟩
        obtain ⟨d₁, q₁, hd₁, heq₁⟩ := exists_lift_arbitrary_polynomial hP₀_prime F₁
        obtain ⟨d₂, q₂, hd₂, heq₂⟩ := exists_lift_arbitrary_polynomial hP₀_prime F₂
        obtain ⟨d₃, q₃, hd₃, hq₃, heq₃⟩ := exists_lift_of_mem_map_fraction hP (F₁ * F₂) hmul
        have heq₁' : Polynomial.C (π d₁) * F₁ = φ q₁ := heq₁
        have heq₂' : Polynomial.C (π d₂) * F₂ = φ q₂ := heq₂
        have heq₃' : Polynomial.C (π d₃) * (F₁ * F₂) = φ q₃ := heq₃
        have hker_prod : ι d₃ * (q₁ * q₂) - ι (d₁ * d₂) * q₃ ∈ RingHom.ker φ := by
          rw [RingHom.mem_ker, map_sub, map_mul φ, map_mul φ, map_mul φ,
            hι d₃, hι (d₁ * d₂), ← heq₁', ← heq₂', ← heq₃', map_mul π, Polynomial.C_mul]
          ring
        have hmem_prod : ι d₃ * (q₁ * q₂) ∈ P := by
          have h1 := hker_le_P hker_prod
          have h2 : ι (d₁ * d₂) * q₃ ∈ P := P.mul_mem_left _ hq₃
          simpa only [sub_add_cancel] using P.add_mem h1 h2
        have hd₃_notP : ι d₃ ∉ P := hd₃
        have hq₁₂ := (hP.mem_or_mem hmem_prod).resolve_left hd₃_notP
        rcases hP.mem_or_mem hq₁₂ with hq₁ | hq₂
        · left
          have hphi : Polynomial.C (π d₁) * F₁ ∈ P_L := heq₁' ▸ Ideal.mem_map_of_mem φ hq₁
          have hc_ne : π d₁ ≠ 0 := mt (hπ_zero_iff d₁).mp hd₁
          have hres := P_L.mul_mem_left (Polynomial.C (π d₁)⁻¹) hphi
          rwa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc_ne, Polynomial.C_1,
            one_mul] at hres
        · right
          have hphi : Polynomial.C (π d₂) * F₂ ∈ P_L := heq₂' ▸ Ideal.mem_map_of_mem φ hq₂
          have hc_ne : π d₂ ≠ 0 := mt (hπ_zero_iff d₂).mp hd₂
          have hres := P_L.mul_mem_left (Polynomial.C (π d₂)⁻¹) hphi
          rwa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc_ne, Polynomial.C_1,
            one_mul] at hres
      let G : Polynomial L := Submodule.IsPrincipal.generator P_L
      have hP_L_eq : P_L = Ideal.span {G} := (Ideal.span_singleton_generator P_L).symm
      have hG_ne : G ≠ 0 := by
        intro h0
        apply hP_L_ne_bot
        rw [hP_L_eq, h0, Ideal.span_singleton_eq_bot]
      have hG_prime : Prime G := (Ideal.span_singleton_prime hG_ne).mp (hP_L_eq ▸ hP_L_prime)
      have hG_irr : Irreducible G := hG_prime.irreducible
      have hG_deg_pos : 0 < G.natDegree := by
        rw [Nat.pos_iff_ne_zero]
        intro hdeg0
        apply hG_irr.not_isUnit
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hG_ne, hdeg0]; rfl)
      obtain ⟨d₀, q_raw, hd₀, hq_raw_P, hq_raw_eq⟩ :=
        exists_lift_of_mem_map_fraction hP G
          (by change G ∈ P_L; rw [hP_L_eq]; exact Ideal.subset_span rfl)
      have hq_raw_eq' : Polynomial.C (π d₀) * G = φ q_raw := hq_raw_eq
      let Q_poly := finSuccEquiv' k v q_raw
      let T_poly : Polynomial (MvPolynomial (Fin m) k) :=
        ∑ i ∈ Finset.range (G.natDegree + 1), Polynomial.C (Q_poly.coeff i) * Polynomial.X ^ i
      let tMax : MvPolynomial (Fin (m + 1)) k := (finSuccEquiv' k v).symm T_poly
      have hT_map : T_poly.map π = Polynomial.C (π d₀) * G := by
        ext i
        rw [Polynomial.coeff_map, coeff_range_sum_C_mul_X_pow_decomp]
        split_ifs with hi
        · have h := congrArg (fun F ↦ F.coeff i) hq_raw_eq'
          rw [show (φ q_raw).coeff i = π (Q_poly.coeff i) from by
            change (Polynomial.map π Q_poly).coeff i = _; rw [Polynomial.coeff_map]] at h
          exact h.symm
        · have hlt : G.natDegree < i := not_le.mp hi
          have hdeg_prod : (Polynomial.C (π d₀) * G).natDegree ≤ G.natDegree :=
            Polynomial.natDegree_C_mul_le _ _
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_prod hlt), map_zero]
      have hT_poly_deg : T_poly.natDegree = G.natDegree := by
        have hT_le : T_poly.natDegree ≤ G.natDegree := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
            (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        have hπ_d₀ : π d₀ ≠ 0 := mt (hπ_zero_iff d₀).mp hd₀
        have hmap_deg : (T_poly.map π).natDegree = G.natDegree := by
          rw [hT_map, Polynomial.natDegree_C_mul hπ_d₀]
        exact le_antisymm hT_le (hmap_deg ▸ Polynomial.natDegree_map_le)
      have hT_coeff_notP₀ : T_poly.leadingCoeff ∉ P₀ := by
        rw [← hπ_zero_iff, Polynomial.leadingCoeff, hT_poly_deg]
        have h : π (T_poly.coeff G.natDegree) = (T_poly.map π).coeff G.natDegree :=
          (Polynomial.coeff_map π G.natDegree).symm
        rw [h, hT_map, Polynomial.coeff_C_mul]
        exact mul_ne_zero (mt (hπ_zero_iff d₀).mp hd₀) (Polynomial.leadingCoeff_ne_zero.mpr hG_ne)
      have htMax_P : tMax ∈ P := by
        have hdiff_ker : q_raw - tMax ∈ RingHom.ker φ := by
          rw [RingHom.mem_ker, map_sub, ← hq_raw_eq',
            show φ tMax = T_poly.map π by simp [φ, tMax],
            hT_map, sub_self]
        have hdiff_P := hker_le_P hdiff_ker
        simpa only [sub_sub_cancel] using P.sub_mem hq_raw_P hdiff_P
      have htMax_deg : degVar v tMax = G.natDegree := by
        rw [← natDegree_finSuccEquiv']
        simpa only [tMax, AlgEquiv.apply_symm_apply] using hT_poly_deg
      have htMax_mvar : mainVar tMax = some v := by
        rw [mainVar_eq_some_iff]
        refine ⟨?_, fun j _ ↦ Fin.le_last j⟩
        by_contra hv_not
        have hd0 := degVar_eq_zero_iff_notMem_vars.mpr hv_not
        rw [htMax_deg] at hd0
        omega
      have htMax_init : init tMax = ι T_poly.leadingCoeff := by
        have h := rename_succAbove_leadingCoeff_finSuccEquiv' htMax_mvar
        rw [← hsucc_eq] at h
        simpa only [tMax, AlgEquiv.apply_symm_apply] using h.symm
      have hreg_init : IsRegularMod (init tMax) (satIdeal T') := by
        have hι_eq : ι T_poly.leadingCoeff = rename (Fin.succAbove v) T_poly.leadingCoeff := by
          dsimp only [ι]; rw [hsucc_eq]
        rw [htMax_init, hι_eq, show T' = T₀.image (rename (Fin.succAbove v)) from hsucc_eq ▸ rfl,
          isRegularMod_rename_succAbove_iff, hT₀_sat]
        exact (PaperLib.Ideal.IsPrime.isRegularMod_iff (hI := hP₀_prime)).mpr hT_coeff_notP₀
      have hgt : ∀ s ∈ T', ∀ w : Fin (m + 1), mainVar s = some w → w < v := by
        intro s hs w hsw
        obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp hs
        rw [mainVar_rename_of_strictMono Fin.strictMono_castSucc t₀] at hsw
        obtain ⟨u, _, huw⟩ := Option.map_eq_some_iff.mp hsw
        rw [← huw]
        exact Fin.castSucc_lt_last u
      have hT'_rc : IsRegularChain T' := by
        cases sq
        · exact hT'_chain
        · exact hT'_chain.isRegularChain
      let T := insert tMax T'
      have hT_rc : IsRegularChain T := hT'_rc.insert_gt htMax_mvar hgt hreg_init
      have hT_sub_P : (T : Set (MvPolynomial (Fin (m + 1)) k)) ⊆ P := by
        intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact htMax_P
        · exact hT'_sub_P hs'
      have hinit_T_notP : initProd T ∉ P := by
        have htMax_notMem : tMax ∉ T' := fun hmem ↦ by
          obtain ⟨t₀, ht₀, heq⟩ := Finset.mem_image.mp hmem
          have hmv : mainVar (ι t₀) = some v := heq ▸ htMax_mvar
          rw [mainVar_rename_of_strictMono Fin.strictMono_castSucc] at hmv
          obtain ⟨u, _, hu⟩ := Option.map_eq_some_iff.mp hmv
          exact (Fin.castSucc_lt_last u).ne hu
        rw [initProd_def, Finset.prod_insert htMax_notMem, ← initProd_def]
        intro hmul
        rcases hP.mem_or_mem hmul with hi | hi'
        · rw [htMax_init] at hi
          exact hT_coeff_notP₀ hi
        · exact hinit'_notP hi'
      have hT_sat : satIdeal T = P := by
        refine le_antisymm ?_ ?_
        · intro q hq
          obtain ⟨e, he⟩ := mem_satIdeal_iff.mp hq
          have hspan_le : Ideal.span (T : Set _) ≤ P := Ideal.span_le.mpr hT_sub_P
          have hpow_notP : initProd T ^ e ∉ P := fun h ↦ hinit_T_notP (hP.mem_of_pow_mem e h)
          exact (hP.mem_or_mem (hspan_le he)).resolve_left hpow_notP
        · intro f hf
          have hpos_deg : 0 < T_poly.natDegree := hT_poly_deg.symm ▸ hG_deg_pos
          obtain ⟨e, U, Rem, hRem_deg, hdiv⟩ :=
            exists_pseudo_div_eq_mul_add (finSuccEquiv' k v f) T_poly hpos_deg
          let u := (finSuccEquiv' k v).symm U
          let rem := (finSuccEquiv' k v).symm Rem
          have hdiv_mv : init tMax ^ e * f = u * tMax + rem := by
            apply (finSuccEquiv' k v).injective
            have hu : finSuccEquiv' k v u = U := (finSuccEquiv' k v).apply_symm_apply U
            have ht : finSuccEquiv' k v tMax = T_poly :=
              (finSuccEquiv' k v).apply_symm_apply T_poly
            have hr : finSuccEquiv' k v rem = Rem := (finSuccEquiv' k v).apply_symm_apply Rem
            rw [map_add, map_mul, map_mul, map_pow, hu, ht, hr, htMax_init]
            dsimp only [ι]
            rw [hsucc_eq, finSuccEquiv'_rename_succAbove, ← map_pow]
            exact hdiv
          have hrem_P : rem ∈ P := by
            have h1 : init tMax ^ e * f ∈ P := P.mul_mem_left _ hf
            have h2 : u * tMax ∈ P := P.mul_mem_left _ htMax_P
            have hsub := P.sub_mem h1 h2
            rwa [hdiv_mv, add_sub_cancel_left] at hsub
          have hrem_ker : rem ∈ RingHom.ker φ := by
            have hrem_L : φ rem ∈ P_L := Ideal.mem_map_of_mem φ hrem_P
            rw [hP_L_eq, Ideal.mem_span_singleton] at hrem_L
            rw [RingHom.mem_ker]
            by_contra hrem0
            have hle := Polynomial.natDegree_le_of_dvd hrem_L hrem0
            have hlt : (φ rem).natDegree < G.natDegree := by
              rw [show φ rem = Rem.map π by simp [φ, rem]]
              exact Polynomial.natDegree_map_le.trans_lt (hT_poly_deg ▸ hRem_deg)
            omega
          have hrem_sat : rem ∈ satIdeal T :=
            satIdeal_mono_of_subset (Finset.subset_insert tMax T') (hker_phi ▸ hrem_ker)
          have hmul_sat : init tMax ^ e * f ∈ satIdeal T := by
            rw [hdiv_mv]
            exact Ideal.add_mem _ (Ideal.mul_mem_left _ _
              (span_le_satIdeal T (Ideal.subset_span (Finset.mem_insert_self tMax T')))) hrem_sat
          rcases eq_or_ne e 0 with rfl | he0
          · simpa using hmul_sat
          · have hinit_reg : IsRegularMod (init tMax) (satIdeal T) :=
              isRegularMod_init_of_mem_satIdeal hT_rc.satIdeal_ne_top (Finset.mem_insert_self _ _)
            exact ((isRegularMod_pow_iff he0).mpr hinit_reg).mem_of_mul_mem hmul_sat
      refine ⟨T, ?_, hT_sat⟩
      cases sq with
      | false => exact hT_rc
      | true =>
        have _ : CharZero k := hsq rfl
        have hcharL : CharZero L := by
          have hkD : Function.Injective (π.comp (C : k →+* MvPolynomial (Fin m) k)) :=
            RingHom.injective _
          exact charZero_of_injective_ringHom hkD
        refine isSquarefreeChain_iff.mpr ⟨hT_rc, fun s hs ↦ ?_⟩
        rw [hT_sat]
        refine (PaperLib.Ideal.IsPrime.isRegularMod_iff (hI := hP)).mpr ?_
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · intro hmd_mem
          have hmd_L : φ (mainDeriv tMax) ∈ P_L := Ideal.mem_map_of_mem φ hmd_mem
          have hderiv_map : φ (mainDeriv tMax) = (Polynomial.C (π d₀) * G).derivative := by
            rw [mainDeriv_eq_pderiv_of_mainVar_eq_some htMax_mvar]
            have h1 : φ (pderiv v tMax) = (finSuccEquiv' k v (pderiv v tMax)).map π := rfl
            rw [h1, finSuccEquiv'_pderiv,
              show finSuccEquiv' k v tMax = T_poly from (finSuccEquiv' k v).apply_symm_apply T_poly,
              ← Polynomial.derivative_map, hT_map]
          rw [hderiv_map, Polynomial.derivative_C_mul, hP_L_eq, Ideal.mem_span_singleton] at hmd_L
          have hG_dvd_deriv : G ∣ G.derivative := by
            have hπ_d₀ : π d₀ ≠ 0 := mt (hπ_zero_iff d₀).mp hd₀
            obtain ⟨q, hq⟩ := hmd_L
            refine ⟨Polynomial.C (π d₀)⁻¹ * q, ?_⟩
            calc
              G.derivative = Polynomial.C (π d₀)⁻¹ * (Polynomial.C (π d₀) * G.derivative) := by
                rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hπ_d₀, Polynomial.C_1, one_mul]
              _ = Polynomial.C (π d₀)⁻¹ * (G * q) := by rw [hq]
              _ = G * (Polynomial.C (π d₀)⁻¹ * q) := by ring
          have hG_sep : G.derivative ≠ 0 :=
            Polynomial.derivative_ne_zero.mpr hG_deg_pos.ne'
          have hle := Polynomial.natDegree_le_of_dvd hG_dvd_deriv hG_sep
          have hlt : G.derivative.natDegree < G.natDegree :=
            Polynomial.natDegree_derivative_lt hG_deg_pos.ne'
          omega
        · obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp hs'
          rw [mainDeriv_rename_of_strictMono Fin.strictMono_castSucc t₀]
          have hmd₀_not := (IsSquarefreeChain.isRegularMod_mainDeriv hT₀_chain ht₀).notMem
          rwa [hT₀_sat] at hmd₀_not

/-- Over any field `k`, every prime ideal `P` of `MvPolynomial (Fin n) k` equals `satIdeal T` for
some regular chain `T`. -/
theorem exists_isRegularChain_satIdeal_eq_of_isPrime {k : Type*} [Field k] {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n) k)} (hP : P.IsPrime) :
    ∃ T : Finset (MvPolynomial (Fin n) k), IsRegularChain T ∧ satIdeal T = P := by
  simpa using exists_chain_satIdeal_eq_of_isPrime_aux (k := k) false (fun h ↦ by cases h) n P hP

/-- Over a field `k` of characteristic zero, every prime ideal `P` of `MvPolynomial (Fin n) k`
equals `satIdeal T` for some squarefree regular chain `T`. -/
theorem exists_isSquarefreeChain_satIdeal_eq_of_isPrime {k : Type*} [Field k] [CharZero k] {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n) k)} (hP : P.IsPrime) :
    ∃ T : Finset (MvPolynomial (Fin n) k), IsSquarefreeChain T ∧ satIdeal T = P := by
  simpa using exists_chain_satIdeal_eq_of_isPrime_aux (k := k) true (fun _ ↦ inferInstance) n P hP

end PrimeChain

/-! ### 2. Triangular decompositions of finite polynomial systems -/

section TriangularDecomposition

/-- A finite set `𝒯` of regular chains is a *triangular decomposition* of `F` over `K` if
`zeroLocus K (Ideal.span F) = ⋃ T ∈ 𝒯, quasiComponent K T`. -/
def IsTriangularDecomposition {k : Type*} [Field k] (K : Type*) [Field K] [Algebra k K]
    {n : ℕ} (F : Finset (MvPolynomial (Fin n) k))
    (𝒯 : Finset (Finset (MvPolynomial (Fin n) k))) : Prop :=
  (∀ T ∈ 𝒯, IsRegularChain T) ∧
    zeroLocus K (Ideal.span (F : Set (MvPolynomial (Fin n) k))) =
      ⋃ T ∈ 𝒯, quasiComponent K T

/-- Definitional formula for `PaperLib.MvPolynomial.IsTriangularDecomposition`. -/
theorem isTriangularDecomposition_def {k : Type*} [Field k] (K : Type*) [Field K]
    [Algebra k K] {n : ℕ} (F : Finset (MvPolynomial (Fin n) k))
    (𝒯 : Finset (Finset (MvPolynomial (Fin n) k))) :
    IsTriangularDecomposition K F 𝒯 =
      ((∀ T ∈ 𝒯, IsRegularChain T) ∧
        zeroLocus K (Ideal.span (F : Set (MvPolynomial (Fin n) k))) =
          ⋃ T ∈ 𝒯, quasiComponent K T) := by
  rfl

/-- Logical characterization of `PaperLib.MvPolynomial.IsTriangularDecomposition`. -/
theorem isTriangularDecomposition_iff {k : Type*} [Field k] (K : Type*) [Field K]
    [Algebra k K] {n : ℕ} {F : Finset (MvPolynomial (Fin n) k)}
    {𝒯 : Finset (Finset (MvPolynomial (Fin n) k))} :
    IsTriangularDecomposition K F 𝒯 ↔
      (∀ T ∈ 𝒯, IsRegularChain T) ∧
        zeroLocus K (Ideal.span (F : Set (MvPolynomial (Fin n) k))) =
          ⋃ T ∈ 𝒯, quasiComponent K T := by
  exact Iff.rfl

/-- Over an algebraically closed extension `K / k`, a finite polynomial system `F` has a `K`-zero
if and only if any triangular decomposition `𝒯` of `F` is nonempty. -/
theorem IsTriangularDecomposition.nonempty_zeroLocus_iff_nonempty {k K : Type*} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] {n : ℕ} {F : Finset (MvPolynomial (Fin n) k)}
    {𝒯 : Finset (Finset (MvPolynomial (Fin n) k))} (h𝒯 : IsTriangularDecomposition K F 𝒯) :
    (zeroLocus K (Ideal.span (F : Set (MvPolynomial (Fin n) k)))).Nonempty ↔ 𝒯.Nonempty := by
  rw [h𝒯.2]
  constructor
  · rintro ⟨x, hx⟩
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨T, hT, -⟩ := hx
    exact ⟨T, hT⟩
  · rintro ⟨T, hT⟩
    obtain ⟨x, hx⟩ := (h𝒯.1 T hT).quasiComponent_nonempty (K := K)
    exact ⟨x, Set.mem_iUnion₂.mpr ⟨T, hT, hx⟩⟩

private lemma zeroLocus_sInf_finset {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (S : Finset (Ideal (MvPolynomial (Fin n) k))) :
    zeroLocus K (sInf (S : Set (Ideal (MvPolynomial (Fin n) k)))) =
      ⋃ P ∈ S, zeroLocus K P := by
  classical
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hx
    by_contra hcon
    push Not at hcon
    have hmem : ∀ P : {P // P ∈ S}, ∃ f ∈ P.1, aeval x f ≠ 0 := by
      rintro ⟨P, hP⟩
      by_contra hall
      push Not at hall
      exact hcon P hP (fun f hf ↦ hall f hf)
    choose f hfP hfx using hmem
    let g : MvPolynomial (Fin n) k := ∏ P ∈ S.attach, f P
    have hg_mem : g ∈ sInf (S : Set (Ideal (MvPolynomial (Fin n) k))) := by
      rw [Ideal.mem_sInf]
      intro P hP
      have hdvd : f ⟨P, hP⟩ ∣ g := Finset.dvd_prod_of_mem f (Finset.mem_attach S ⟨P, hP⟩)
      obtain ⟨r, hr⟩ := hdvd
      rw [hr]
      exact Ideal.mul_mem_right _ _ (hfP ⟨P, hP⟩)
    have hgx : aeval x g = 0 := hx g hg_mem
    rw [map_prod, Finset.prod_eq_zero_iff] at hgx
    obtain ⟨P, -, hP0⟩ := hgx
    exact hfx P hP0
  · rintro ⟨P, hP, hxP⟩
    exact zeroLocus_anti_mono (sInf_le hP) hxP

private lemma zeroLocus_sup_eq {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) k)) :
    zeroLocus K (I ⊔ J) = zeroLocus K I ∩ zeroLocus K J := by
  ext x
  constructor
  · intro hx
    exact ⟨fun g hg ↦ hx g (Ideal.mem_sup_left hg), fun g hg ↦ hx g (Ideal.mem_sup_right hg)⟩
  · rintro ⟨hxI, hxJ⟩ g hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hg
    simp [hxI a ha, hxJ b hb]

private lemma exists_ideal_chain_decomp_aux {k K : Type*} [Field k] [Field K] [Algebra k K]
    {n : ℕ} (sq : Bool) (hsq : sq = true → CharZero k) :
    ∀ I : Ideal (MvPolynomial (Fin n) k),
      ∃ 𝒯 : Finset (Finset (MvPolynomial (Fin n) k)),
        (∀ T ∈ 𝒯, if sq then IsSquarefreeChain T else IsRegularChain T) ∧
          zeroLocus K I = ⋃ T ∈ 𝒯, quasiComponent K T := by
  classical
  by_contra hnot
  obtain ⟨I₀, hI₀⟩ := not_forall.mp hnot
  let Bad : Set (Ideal (MvPolynomial (Fin n) k)) :=
    {I | ¬ ∃ 𝒯 : Finset (Finset (MvPolynomial (Fin n) k)),
      (∀ T ∈ 𝒯, if sq then IsSquarefreeChain T else IsRegularChain T) ∧
        zeroLocus K I = ⋃ T ∈ 𝒯, quasiComponent K T}
  obtain ⟨(I : Ideal (MvPolynomial (Fin n) k)), hI_bad, hI_max⟩ :=
    set_has_maximal_iff_noetherian.mpr inferInstance Bad ⟨I₀, hI₀⟩
  by_cases htop : I = ⊤
  · subst htop
    apply hI_bad
    refine ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), ?_⟩
    ext x
    simp
  · have hfin : I.minimalPrimes.Finite :=
      Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) k) I
    let M : Finset (Ideal (MvPolynomial (Fin n) k)) := hfin.toFinset
    have hM_coe : (M : Set (Ideal (MvPolynomial (Fin n) k))) = I.minimalPrimes := hfin.coe_toFinset
    have hM_cov : ∀ P : {P // P ∈ M},
        ∃ 𝒯 : Finset (Finset (MvPolynomial (Fin n) k)),
          (∀ T ∈ 𝒯, if sq then IsSquarefreeChain T else IsRegularChain T) ∧
            zeroLocus K P.1 = ⋃ T ∈ 𝒯, quasiComponent K T := by
      rintro ⟨P, hPM⟩
      have hP_min : P ∈ I.minimalPrimes := hM_coe ▸ hPM
      have hP_prime : P.IsPrime := hP_min.1.1
      have hIP : I ≤ P := hP_min.1.2
      obtain ⟨T_P, hT_P_chain, hT_P_sat⟩ :=
        exists_chain_satIdeal_eq_of_isPrime_aux (k := k) sq hsq n P hP_prime
      have hT_P_rc : IsRegularChain T_P := by
        cases sq
        · exact hT_P_chain
        · exact hT_P_chain.isRegularChain
      have hinit_notP : initProd T_P ∉ P := by
        rw [← hT_P_sat]
        exact (isRegularMod_initProd_satIdeal hT_P_rc.satIdeal_ne_top).notMem
      let J := P ⊔ Ideal.span {initProd T_P}
      have hIJ : I < J := lt_of_le_of_lt hIP
        (lt_of_le_not_ge le_sup_left fun hle ↦
          hinit_notP (hle (Ideal.mem_sup_right (Ideal.subset_span rfl))))
      have hJ_good : J ∉ Bad := fun hJ ↦ hI_max J hJ hIJ
      simp only [Bad, Set.mem_ofPred_eq, not_not] at hJ_good
      obtain ⟨𝒯_J, h𝒯_J_chain, h𝒯_J_eq⟩ := hJ_good
      refine ⟨insert T_P 𝒯_J, fun T hT ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hT with rfl | hT'
        · exact hT_P_chain
        · exact h𝒯_J_chain T hT'
      · ext x
        simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop, exists_eq_or_imp]
        constructor
        · intro hx
          by_cases hinit_x : aeval x (initProd T_P) = 0
          · right
            have hxJ : x ∈ zeroLocus K J := by
              rw [zeroLocus_sup_eq]
              refine ⟨hx, fun g hg ↦ ?_⟩
              obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hg
              simp [hinit_x]
            rw [h𝒯_J_eq, Set.mem_iUnion₂] at hxJ
            obtain ⟨T, hT, hxT⟩ := hxJ
            exact ⟨T, hT, hxT⟩
          · left
            exact mem_quasiComponent_iff.mpr ⟨fun t ht ↦
              hx t (hT_P_sat ▸ span_le_satIdeal T_P (Ideal.subset_span ht)), hinit_x⟩
        · rintro (hxW | ⟨T, hT, hxT⟩)
          · exact hT_P_sat ▸ quasiComponent_subset_zeroLocus_satIdeal T_P hxW
          · have hxJ : x ∈ zeroLocus K J := h𝒯_J_eq ▸ Set.mem_iUnion₂.mpr ⟨T, hT, hxT⟩
            rw [zeroLocus_sup_eq] at hxJ
            exact hxJ.1
    choose 𝒯_P h𝒯_P_chain h𝒯_P_eq using hM_cov
    apply hI_bad
    refine ⟨M.attach.biUnion 𝒯_P, fun T hT ↦ ?_, ?_⟩
    · obtain ⟨P, -, hTP⟩ := Finset.mem_biUnion.mp hT
      exact h𝒯_P_chain P T hTP
    · have hrad : zeroLocus K I =
          zeroLocus K (sInf (M : Set (Ideal (MvPolynomial (Fin n) k)))) := by
        rw [hM_coe, Ideal.sInf_minimalPrimes, zeroLocus_radical]
      rw [hrad, zeroLocus_sInf_finset]
      ext x
      simp only [Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_attach, true_and, exists_prop]
      constructor
      · rintro ⟨P, hPM, hxP⟩
        rw [h𝒯_P_eq ⟨P, hPM⟩, Set.mem_iUnion₂] at hxP
        obtain ⟨T, hT, hxT⟩ := hxP
        exact ⟨T, ⟨⟨P, hPM⟩, hT⟩, hxT⟩
      · rintro ⟨T, ⟨P, hT⟩, hxT⟩
        refine ⟨P.1, P.2, ?_⟩
        rw [h𝒯_P_eq P]
        exact Set.mem_iUnion₂.mpr ⟨T, hT, hxT⟩

/-- Over any field `k` and field extension `K / k`, every finite polynomial system `F` admits a
finite triangular decomposition `𝒯`. -/
theorem exists_isTriangularDecomposition {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (F : Finset (MvPolynomial (Fin n) k)) :
    ∃ 𝒯 : Finset (Finset (MvPolynomial (Fin n) k)), IsTriangularDecomposition K F 𝒯 := by
  obtain ⟨𝒯, h𝒯_chain, h𝒯_eq⟩ := exists_ideal_chain_decomp_aux (k := k) (K := K) false
    (fun h ↦ by cases h) (Ideal.span (F : Set (MvPolynomial (Fin n) k)))
  exact ⟨𝒯, h𝒯_chain, h𝒯_eq⟩

/-- Over a field `k` of characteristic zero and any field extension `K / k`, every finite
polynomial system `F` admits a finite triangular decomposition `𝒯` into squarefree regular
chains. -/
theorem exists_isSquarefreeChain_triangularDecomposition {k K : Type*} [Field k] [CharZero k]
    [Field K] [Algebra k K] {n : ℕ} (F : Finset (MvPolynomial (Fin n) k)) :
    ∃ 𝒯 : Finset (Finset (MvPolynomial (Fin n) k)),
      IsTriangularDecomposition K F 𝒯 ∧ ∀ T ∈ 𝒯, IsSquarefreeChain T := by
  obtain ⟨𝒯, h𝒯_chain, h𝒯_eq⟩ := exists_ideal_chain_decomp_aux (k := k) (K := K) true
    (fun _ ↦ inferInstance) (Ideal.span (F : Set (MvPolynomial (Fin n) k)))
  have hsq : ∀ T ∈ 𝒯, IsSquarefreeChain T := fun T hT ↦ by simpa using h𝒯_chain T hT
  exact ⟨𝒯, ⟨fun T hT ↦ (hsq T hT).isRegularChain, h𝒯_eq⟩, hsq⟩

end TriangularDecomposition

/-! ### 3. Concrete triangular decomposition witness on `Fin 2` over `ℚ` -/

section ConcreteWitness

/-- Concrete triangular decomposition witness in `MvPolynomial (Fin 2) ℚ`:
`{X 0 ^ 2 - 1, (X 0 - 1) * X 1}` decomposes into `{{X 0 - 1}, {X 0 + 1, X 1}}`. -/
theorem isTriangularDecomposition_witness_fin_two_rat :
    let F : Finset (MvPolynomial (Fin 2) ℚ) := {X 0 ^ 2 - 1, (X 0 - 1) * X 1}
    let T₁ : Finset (MvPolynomial (Fin 2) ℚ) := {X 0 - 1}
    let T₂ : Finset (MvPolynomial (Fin 2) ℚ) := {X 0 + 1, X 1}
    IsTriangularDecomposition ℂ F {T₁, T₂} := by
  intro F T₁ T₂
  have hm0_sub : mainVar ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) - 1) = some 0 ∧
      init ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) - 1) = 1 := by
    rw [show (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) - 1 = 1 * X 0 ^ 1 - C 1 by simp]
    exact mainVar_and_init_mul_X_pow_sub_C one_ne_zero (fun _ h ↦ by simp at h) le_rfl 1
  have hm0_add : mainVar ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) + 1) = some 0 ∧
      init ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) + 1) = 1 := by
    rw [show (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) + 1 = 1 * X 0 ^ 1 - C (-1) by
      simp [sub_eq_add_neg]]
    exact mainVar_and_init_mul_X_pow_sub_C one_ne_zero (fun _ h ↦ by simp at h) le_rfl (-1)
  have hm1 : mainVar (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) = some 1 ∧
      init (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) = 1 :=
    ⟨mainVar_X 1, init_X 1⟩
  have hrc₁ : IsRegularChain T₁ := by
    simpa [T₁] using isRegularChain_empty.insert_gt hm0_sub.1
      (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (by rw [hm0_sub.2, satIdeal_empty, isRegularMod_one_iff]; exact bot_ne_top)
  have hrc_add : IsRegularChain ({X 0 + 1} : Finset (MvPolynomial (Fin 2) ℚ)) := by
    simpa using isRegularChain_empty.insert_gt hm0_add.1
      (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (by rw [hm0_add.2, satIdeal_empty, isRegularMod_one_iff]; exact bot_ne_top)
  have hrc₂ : IsRegularChain T₂ := by
    have hgt : ∀ s ∈ ({X 0 + 1} : Finset (MvPolynomial (Fin 2) ℚ)), ∀ w : Fin 2,
        mainVar s = some w → w < 1 := fun s hs w hsw ↦ by
      rw [Finset.mem_singleton.mp hs, hm0_add.1] at hsw
      rw [← Option.some.inj hsw]
      decide
    have h1 := hrc_add.insert_gt hm1.1 hgt (by
      rw [hm1.2, isRegularMod_one_iff]
      exact hrc_add.satIdeal_ne_top)
    rwa [Finset.pair_comm] at h1
  refine ⟨fun T hT ↦ ?_, ?_⟩
  · rcases Finset.mem_insert.mp hT with rfl | hT2
    · exact hrc₁
    · rw [Finset.mem_singleton.mp hT2]
      exact hrc₂
  · ext x
    simp only [zeroLocus_span, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_insert,
      Finset.mem_singleton, mem_quasiComponent_iff, exists_prop]
    have hx_sub : aeval x (X (0 : Fin 2) - 1 : MvPolynomial (Fin 2) ℚ) = x 0 - 1 := by simp
    have hx_add : aeval x (X (0 : Fin 2) + 1 : MvPolynomial (Fin 2) ℚ) = x 0 + 1 := by simp
    have hx_1 : aeval x (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) = x 1 := by simp
    have hsq : aeval x (X (0 : Fin 2) ^ 2 - 1 : MvPolynomial (Fin 2) ℚ) = x 0 ^ 2 - 1 := by simp
    have hmul : aeval x ((X (0 : Fin 2) - 1) * X 1 : MvPolynomial (Fin 2) ℚ) =
        (x 0 - 1) * x 1 := by simp
    have hinit₁ : aeval x (initProd T₁) = 1 := by
      rw [initProd_def, Finset.prod_singleton, hm0_sub.2, map_one]
    have hinit₂ : aeval x (initProd T₂) = 1 := by
      have hne : (X (0 : Fin 2) + 1 : MvPolynomial (Fin 2) ℚ) ≠ X 1 := fun h ↦ by
        apply_fun mainVar at h
        rw [hm0_add.1, hm1.1] at h
        exact absurd (Option.some.inj h) (by decide)
      rw [initProd_def, Finset.prod_insert (Finset.notMem_singleton.mpr hne),
        Finset.prod_singleton, hm0_add.2, hm1.2, mul_one, map_one]
    constructor
    · intro hxF
      have hf1 : x 0 ^ 2 - 1 = 0 := hsq ▸ hxF _ (Finset.mem_insert_self _ _)
      have hf2 : (x 0 - 1) * x 1 = 0 :=
        hmul ▸ hxF _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hfac : (x 0 - 1) * (x 0 + 1) = 0 := by linear_combination hf1
      rcases mul_eq_zero.mp hfac with hx0 | hx0
      · refine ⟨T₁, Or.inl rfl, fun t ht ↦ ?_, by rw [hinit₁]; exact one_ne_zero⟩
        rw [Finset.mem_singleton.mp ht, hx_sub]
        exact hx0
      · have hx0_ne : x 0 - 1 ≠ 0 := by
          intro h
          have h2 : (2 : ℂ) = 0 := by linear_combination hx0 - h
          norm_num at h2
        have hx1 : x 1 = 0 := (mul_eq_zero.mp hf2).resolve_left hx0_ne
        refine ⟨T₂, Or.inr rfl, fun t ht ↦ ?_, by rw [hinit₂]; exact one_ne_zero⟩
        rcases Finset.mem_insert.mp ht with rfl | ht1
        · exact hx_add ▸ hx0
        · rw [Finset.mem_singleton.mp ht1]
          exact hx_1 ▸ hx1
    · rintro ⟨T, rfl | rfl, hT, -⟩ p hp
      · have hx0 : x 0 - 1 = 0 := hx_sub ▸ hT _ (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.mp hp with rfl | hp1
        · rw [hsq]; linear_combination (x 0 + 1) * hx0
        · rw [Finset.mem_singleton.mp hp1, hmul, hx0, zero_mul]
      · have hx0 : x 0 + 1 = 0 := hx_add ▸ hT _ (Finset.mem_insert_self _ _)
        have hx1 : x 1 = 0 := hx_1 ▸ hT _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases Finset.mem_insert.mp hp with rfl | hp1
        · rw [hsq]; linear_combination (x 0 - 1) * hx0
        · rw [Finset.mem_singleton.mp hp1, hmul, hx1, mul_zero]

end ConcreteWitness

end PaperLib.MvPolynomial

end
