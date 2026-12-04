module

public import PaperLib.AlgebraicGeometry.Surface.ComplexDelPezzo.WeylTransport

import TauCeti.RingTheory.MvPolynomial.OrderAt

/-!
# Multiplicity-Space Vanishing and Coordinate Non-Divisibility on Complex Del Pezzo Surfaces

For $0 \le r \le 8$ and a configuration $p : \mathrm{Fin}\,r \to \mathbb{P}^2(\mathbb{C})$ in del
Pezzo general position, this module proves by strong induction on degree via Noether--Cremona
descent that the polynomial multiplicity space $V_p(d, m)$ vanishes whenever $d \ge 1$ and
$\sum_i m_i \ge 3 d$, deduces exactness of base-point multiplicities and coordinate-line
non-divisibility for positive-degree $(-1)$-curves, and constructs the canonical homogeneous
generator `AlgebraicGeometry.delPezzoLinePoly` of $V_p(\ell_1, -\ell_2)$.

## Main declarations

* `AlgebraicGeometry.polyMultiplicitySpace_eq_bot_of_three_mul_le_sum`:
  vanishing of $V_p(d, m)$ for $r \le 8$, $d \ge 1$, and $\sum_i m_i \ge 3 d$.
* `AlgebraicGeometry.not_hasProjMultiplicityAtLeast_succ_of_isDelPezzoMinusOne`:
  no nonzero $F \in V_p(\ell_1, -\ell_2)$ ($\ell \in \mathcal{E}(r)$, $\ell_1 \ge 1$) vanishes to
  order $\ge -\ell_2(i) + 1$ at $p_i$.
* `AlgebraicGeometry.not_dvd_X_of_isDelPezzoMinusOne_stdThreePoints`:
  no coordinate linear form $X_k$ divides a nonzero $F \in V_p(\ell_1, -\ell_2)$ when
  $p_0, p_1, p_2$ are the coordinate vertices and both $\ell$ and $s_{0, 1, 2}(\ell)$ have
  positive degree.
* `AlgebraicGeometry.delPezzoLinePoly`, `AlgebraicGeometry.delPezzoLinePoly_mem`,
  `AlgebraicGeometry.delPezzoLinePoly_ne_zero`,
  `AlgebraicGeometry.exists_smul_eq_of_mem_polyMultiplicitySpace_minusOne`:
  canonical generator of the $1$-dimensional polynomial space of a positive-degree $(-1)$-class.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace AlgebraicGeometry

local notation "ℂ³" => Fin 3 → ℂ
local notation "ℙ²" => ℙ ℂ (Fin 3 → ℂ)

section MultiplicityVanishing

private lemma exists_perm_three_vanishing {r : ℕ} (hr3 : 3 ≤ r) {i₀ i₁ i₂ : Fin r}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ∃ σ : Equiv.Perm (Fin r),
      σ ⟨0, by omega⟩ = i₀ ∧ σ ⟨1, by omega⟩ = i₁ ∧ σ ⟨2, by omega⟩ = i₂ := by
  let τ₁ : Equiv.Perm (Fin r) := Equiv.swap ⟨0, by omega⟩ i₀
  have hne1 : τ₁.symm i₁ ≠ ⟨0, by omega⟩ := fun h ↦
    h01.symm (by simpa [τ₁] using congrArg τ₁ h)
  let τ₂ : Equiv.Perm (Fin r) := Equiv.swap ⟨1, by omega⟩ (τ₁.symm i₁)
  let σ₂ := τ₂.trans τ₁
  have hs0 : σ₂ ⟨0, by omega⟩ = i₀ := by
    have h01' : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    change τ₁ (τ₂ ⟨0, by omega⟩) = i₀
    rw [Equiv.swap_apply_of_ne_of_ne h01' hne1.symm]; simp [τ₁]
  have hs1 : σ₂ ⟨1, by omega⟩ = i₁ := by simp [σ₂, τ₁, τ₂]
  have hne0 : σ₂.symm i₂ ≠ ⟨0, by omega⟩ := fun h ↦
    h02.symm (by simpa [hs0] using congrArg σ₂ h)
  have hne1' : σ₂.symm i₂ ≠ ⟨1, by omega⟩ := fun h ↦
    h12.symm (by simpa [hs1] using congrArg σ₂ h)
  let τ₃ : Equiv.Perm (Fin r) := Equiv.swap ⟨2, by omega⟩ (σ₂.symm i₂)
  refine ⟨τ₃.trans σ₂, ?_, ?_, ?_⟩
  · have h02' : (⟨0, by omega⟩ : Fin r) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    simp [τ₃, hs0, Equiv.swap_apply_of_ne_of_ne h02' hne0.symm]
  · have h12' : (⟨1, by omega⟩ : Fin r) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    simp [τ₃, hs1, Equiv.swap_apply_of_ne_of_ne h12' hne1'.symm]
  · simp [τ₃]

private lemma eq_C_of_isHomogeneous_zero {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous 0) :
    F = MvPolynomial.C (F.coeff 0) := by
  ext s
  rw [MvPolynomial.coeff_C]
  split_ifs with hs
  · subst hs; rfl
  · exact hF.coeff_eq_zero (by
      rw [Finsupp.degree_eq_sum]
      intro h0; apply hs; ext k
      exact (Finset.sum_eq_zero_iff.mp h0 k (Finset.mem_univ k)).symm)

private lemma sum_three_eq_of_mem_support {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) {s : Fin 3 →₀ ℕ} (hs : s ∈ F.support) :
    s 0 + s 1 + s 2 = d := by
  have hd : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hF (MvPolynomial.mem_support_iff.mp hs)
  rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hd

private lemma eq_zero_of_isHomogeneous_and_lt_mult {F : MvPolynomial (Fin 3) ℂ} {d m : ℕ}
    {p : ℙ²} (hF : F.IsHomogeneous d) (hm : HasProjMultiplicityAtLeast F p m) (hdm : d < m) :
    F = 0 := by
  obtain ⟨g, hg⟩ := exists_centeredFrameAt p
  rw [isCenteredFrameAt_def] at hg
  have hmap : Projectivization.map g.toLinearMap g.injective (stdThreePoints 0) = p := by
    rw [stdThreePoints_def, Projectivization.map_mk, ← hg]
    congr 1; apply congrArg g; funext k; fin_cases k <;> simp
  set G := MvPolynomial.linearSubst (LinearMap.toMatrix' g.toLinearMap) F
  have hG_hom : G.IsHomogeneous d := hF.linearSubst _
  have hG_mult : HasProjMultiplicityAtLeast G (stdThreePoints 0) m := by
    rwa [hasProjMultiplicityAtLeast_linearSubst_iff, hmap]
  have hG0 : G = 0 := by
    ext s
    have h0 : (0 : MvPolynomial (Fin 3) ℂ).coeff s = 0 := by simp
    rw [h0]
    exact coeff_eq_zero_of_hasProjMultiplicityAtLeast_stdThreePoints hG_hom hG_mult (by omega)
  have hinv := congrArg (MvPolynomial.linearSubst (LinearMap.toMatrix' g.symm.toLinearMap)) hG0
  simpa [G, ← MvPolynomial.linearSubst_mul_apply, ← LinearMap.toMatrix'_comp] using hinv

private lemma cremonaPullback_monomial_aux (s : Fin 3 →₀ ℕ) (c : ℂ) :
    cremonaPullback (MvPolynomial.monomial s c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm ![s 1 + s 2, s 0 + s 2, s 0 + s 1]) c := by
  rw [cremonaPullback_def, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Finsupp.equivFunOnFinite_symm_apply_apply, mul_pow, pow_add]
  ring

private lemma eq_zero_of_cremonaStrictTransform_eq_zero {d : ℕ} {m : Fin 3 → ℕ}
    {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous d)
    (hm : ∀ k : Fin 3, HasProjMultiplicityAtLeast F (stdThreePoints k) (m k))
    (h0 : cremonaStrictTransform d m F = 0) : F = 0 := by
  have hpull : cremonaPullback F = 0 := by
    rw [← monomial_mul_cremonaStrictTransform hF hm, h0, mul_zero]
  ext s
  have h0s : (0 : MvPolynomial (Fin 3) ℂ).coeff s = 0 := by simp
  rw [h0s]
  by_contra hne
  have hs : s ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
  have hdeg := sum_three_eq_of_mem_support hF hs
  let t : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![s 1 + s 2, s 0 + s 2, s 0 + s 1]
  have hcoeff := congrArg (fun P : MvPolynomial (Fin 3) ℂ ↦ P.coeff t) hpull
  have h0t : (0 : MvPolynomial (Fin 3) ℂ).coeff t = 0 := by simp
  rw [h0t, F.as_sum, map_sum, MvPolynomial.coeff_sum] at hcoeff
  have hsingle : ∀ u ∈ F.support, u ≠ s →
      (cremonaPullback (MvPolynomial.monomial u (F.coeff u))).coeff t = 0 := fun u hu hus ↦ by
    have hu_deg := sum_three_eq_of_mem_support hF hu
    rw [cremonaPullback_monomial_aux, MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq
    exfalso; apply hus; ext k
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) heq
    have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) heq
    have h2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq
    simp [t] at h0 h1 h2
    have heq0 : u 0 = s 0 := by omega
    have heq1 : u 1 = s 1 := by omega
    have heq2 : u 2 = s 2 := by omega
    fin_cases k <;> assumption
  rw [Finset.sum_eq_single s hsingle (fun h ↦ (h hs).elim), cremonaPullback_monomial_aux,
    MvPolynomial.coeff_monomial, ite_eq_left rfl] at hcoeff
  exact hne hcoeff

/-- Vanishing of polynomial multiplicity spaces when $\sum m_i \ge 3 d$: for $r \le 8$, `pts` in
del Pezzo general position, $d \ge 1$, and $\sum_i m_i \ge 3 d$,
`polyMultiplicitySpace pts d m = ⊥`. -/
theorem polyMultiplicitySpace_eq_bot_of_three_mul_le_sum {r : ℕ} (hr8 : r ≤ 8)
    {pts : Fin r → ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    {d : ℕ} (hd : 1 ≤ d) {m : Fin r → ℕ} (hsum : 3 * d ≤ ∑ i : Fin r, m i) :
    polyMultiplicitySpace pts d m = ⊥ := by
  induction d using Nat.strong_induction_on generalizing pts m with
  | ind d ih =>
    rw [Submodule.eq_bot_iff]
    intro F hF
    obtain ⟨hF_hom, hF_mult⟩ := mem_polyMultiplicitySpace_iff.mp hF
    by_cases hex_gt : ∃ i : Fin r, d < m i
    · obtain ⟨i, hi⟩ := hex_gt
      exact eq_zero_of_isHomogeneous_and_lt_mult hF_hom (hF_mult i) hi
    push Not at hex_gt
    have hr3 : 3 ≤ r := by
      by_contra! hr2
      have hle : ∑ i : Fin r, m i ≤ r * d :=
        (Finset.sum_le_sum fun i _ ↦ hex_gt i).trans (by simp)
      nlinarith
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ m
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hs1_ne : (Finset.univ.erase i₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; omega
    obtain ⟨i₁, hi₁_mem, hi₁_max⟩ := Finset.exists_max_image (Finset.univ.erase i₀) m hs1_ne
    have hs2_ne : ((Finset.univ.erase i₀).erase i₁).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi₁_mem,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; omega
    obtain ⟨i₂, hi₂_mem, hi₂_max⟩ :=
      Finset.exists_max_image ((Finset.univ.erase i₀).erase i₁) m hs2_ne
    have h01 : i₀ ≠ i₁ := (Finset.mem_erase.mp hi₁_mem).1.symm
    have h12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂_mem).1.symm
    have h02 : i₀ ≠ i₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₂_mem).2).1.symm
    have hord1 : m i₁ ≤ m i₀ := hi₀_max i₁ (Finset.mem_univ i₁)
    have hord2 : m i₂ ≤ m i₁ := hi₁_max i₂ (Finset.mem_erase.mp hi₂_mem).2
    let R := ((Finset.univ.erase i₀).erase i₁).erase i₂
    have hR_sum : ∑ x ∈ R, m x + m i₂ + m i₁ + m i₀ = ∑ x : Fin r, m x := by
      have e3 := Finset.sum_erase_add ((Finset.univ.erase i₀).erase i₁) m hi₂_mem
      have e2 := Finset.sum_erase_add (Finset.univ.erase i₀) m hi₁_mem
      have e1 := Finset.sum_erase_add Finset.univ m (Finset.mem_univ i₀)
      dsimp [R]; omega
    have hR_le : ∑ x ∈ R, m x ≤ 5 * m i₂ := by
      have h1 : ∑ x ∈ R, m x ≤ R.card * m i₂ := by
        simpa [Finset.sum_const, smul_eq_mul] using
          Finset.sum_le_sum fun x hx ↦ hi₂_max x (Finset.mem_erase.mp hx).2
      have hcard : R.card ≤ 5 := by
        dsimp [R]
        rw [Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem hi₁_mem,
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; omega
      exact h1.trans (Nat.mul_le_mul_right _ hcard)
    have hgt_d : d < m i₀ + m i₁ + m i₂ := by omega
    obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_three_vanishing hr3 h01 h02 h12
    have hgp₁ : IsInDelPezzoGeneralPosition (pts ∘ σ) :=
      (isInDelPezzoGeneralPosition_comp_perm_iff σ).mpr hgp
    let m₁ : Fin r → ℕ := m ∘ σ
    let A := cremonaFrameEquiv hr3 hgp₁
    have hA := cremonaFrameEquiv_spec hr3 hgp₁
    let q : Fin r → ℙ² := Projectivization.map A.symm.toLinearMap A.symm.injective ∘ (pts ∘ σ)
    have hstd_q : ∀ k : Fin 3, q ⟨k.1, by omega⟩ = stdThreePoints k := fun k ↦ by
      change Projectivization.map A.symm.toLinearMap A.symm.injective
        ((pts ∘ σ) ⟨k.1, by omega⟩) = stdThreePoints k
      rw [← hA k]
      induction stdThreePoints k using Projectivization.ind with
      | h v hv => simp [A, Projectivization.map_mk]
    have hgp_q : IsInDelPezzoGeneralPosition q := hgp₁.map_linearEquiv A.symm
    have htor_q : ∀ j : Fin r, 3 ≤ j.1 → IsInCoordTorus (q j) := fun j hj ↦
      isInCoordTorus_of_isInDelPezzoGeneralPosition_stdThreePoints hr3 hgp_q hstd_q hj
    let e := (polyMultiplicitySpacePermEquiv σ pts d m).trans
      (polyMultiplicitySpaceLinearEquiv A.symm (pts ∘ σ) d m₁)
    let F₁ : MvPolynomial (Fin 3) ℂ := (e ⟨F, hF⟩).1
    suffices hF₁0 : F₁ = 0 by
      have h0 : (⟨F, hF⟩ : polyMultiplicitySpace pts d m) = 0 :=
        e.injective (by rw [map_zero]; exact Subtype.ext hF₁0)
      exact congrArg Subtype.val h0
    have hF₁_mem := mem_polyMultiplicitySpace_iff.mp (e ⟨F, hF⟩).2
    have hF₁_hom : F₁.IsHomogeneous d := hF₁_mem.1
    have hF₁_mult : ∀ i : Fin r, HasProjMultiplicityAtLeast F₁ (q i) (m₁ i) := hF₁_mem.2
    have hm₁_sum : ∑ i : Fin r, m₁ i = ∑ i : Fin r, m i := Equiv.sum_comp σ m
    have hm₁0 : m₁ ⟨0, by omega⟩ = m i₀ := by simp [m₁, hσ0]
    have hm₁1 : m₁ ⟨1, by omega⟩ = m i₁ := by simp [m₁, hσ1]
    have hm₁2 : m₁ ⟨2, by omega⟩ = m i₂ := by simp [m₁, hσ2]
    let m0 : Fin 3 → ℕ := fun k ↦ m₁ ⟨k.1, by omega⟩
    have hm0_vert : ∀ k : Fin 3, HasProjMultiplicityAtLeast F₁ (stdThreePoints k) (m0 k) :=
      fun k ↦ hstd_q k ▸ hF₁_mult ⟨k.1, by omega⟩
    by_cases hgt2d : 2 * d < m0 0 + m0 1 + m0 2
    · ext s; simp only [AddMonoidAlgebra.coeff_zero]; by_contra hne
      have hs : s ∈ F₁.support := MvPolynomial.mem_support_iff.mpr hne
      have hdeg := sum_three_eq_of_mem_support hF₁_hom hs
      have h0 := (hasProjMultiplicityAtLeast_stdThreePoints_iff hF₁_hom 0 (m0 0)).mp
        (hm0_vert 0) s hs
      have h1 := (hasProjMultiplicityAtLeast_stdThreePoints_iff hF₁_hom 1 (m0 1)).mp
        (hm0_vert 1) s hs
      have h2 := (hasProjMultiplicityAtLeast_stdThreePoints_iff hF₁_hom 2 (m0 2)).mp
        (hm0_vert 2) s hs
      omega
    push Not at hgt2d
    let F' := cremonaStrictTransform d m0 F₁
    suffices hF'0 : F' = 0 from eq_zero_of_cremonaStrictTransform_eq_zero hF₁_hom hm0_vert hF'0
    rcases eq_or_lt_of_le hgt2d with heq2d | hlt2d
    · have hF'_hom0 : F'.IsHomogeneous 0 := by
        simpa [heq2d] using isHomogeneous_cremonaStrictTransform hF₁_hom hm0_vert hgt2d
      have hex_pos : ∃ j : Fin r, 3 ≤ j.1 ∧ 1 ≤ m₁ j := by
        by_contra! hall0
        let t3 : Finset (Fin r) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
        have hsub : ∑ i : Fin r, m₁ i = ∑ i ∈ t3, m₁ i := by
          refine (Finset.sum_subset (Finset.subset_univ t3) fun i _ hit ↦ ?_).symm
          have hi3 : 3 ≤ i.1 := by
            by_contra! hlt3
            rcases i with ⟨iv, hiv⟩; interval_cases iv <;> simp [t3] at hit
          have := hall0 i hi3; omega
        have ht3 : ∑ i ∈ t3, m₁ i = m0 0 + m0 1 + m0 2 := by
          simp [t3, m0, Fin.ext_iff, add_assoc]
        omega
      obtain ⟨j, hj3, hmj⟩ := hex_pos
      have hvan := (hasProjMultiplicityAtLeast_one_iff F' (cremonaPoint (q j))).mp
        ((hasProjMultiplicityAtLeast_cremonaStrictTransform_of_isInCoordTorus hF₁_hom hm0_vert hgt2d
          (htor_q j hj3) (hF₁_mult j)).mono hmj)
      have hev0 := (projPolyVanishes_iff_eval_rep hF'_hom0 (cremonaPoint (q j))).mp hvan
      have hF'_C := eq_C_of_isHomogeneous_zero hF'_hom0
      rw [hF'_C, MvPolynomial.eval_C] at hev0
      rw [hF'_C, hev0, map_zero]
    · let d' : ℕ := 2 * d - (m0 0 + m0 1 + m0 2)
      have hd'_pos : 1 ≤ d' := by omega
      have hd'_lt : d' < d := by dsimp [d', m0]; omega
      let m' : Fin r → ℕ := fun i ↦
        if i.1 = 0 then d - m0 1 - m0 2
        else if i.1 = 1 then d - m0 0 - m0 2
        else if i.1 = 2 then d - m0 0 - m0 1
        else m₁ i
      have hF'_mem : F' ∈ polyMultiplicitySpace (stdCremonaPoints q) d' m' := by
        rw [mem_polyMultiplicitySpace_iff]
        refine ⟨isHomogeneous_cremonaStrictTransform hF₁_hom hm0_vert hgt2d, fun i ↦ ?_⟩
        by_cases hi : i.1 < 3
        · rw [stdCremonaPoints_of_lt q hi,
            show i = ⟨(⟨i.1, hi⟩ : Fin 3).1, by omega⟩ from rfl, hstd_q ⟨i.1, hi⟩]
          have hG_hom : F'.IsHomogeneous d' :=
            isHomogeneous_cremonaStrictTransform hF₁_hom hm0_vert hgt2d
          rw [hasProjMultiplicityAtLeast_stdThreePoints_iff hG_hom ⟨i.1, hi⟩ (m' i)]
          intro t ht
          change t ∈ (cremonaStrictTransform d m0 F₁).support at ht
          rw [cremonaStrictTransform_def] at ht
          obtain ⟨s, hs, ht_mem⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ht)
          have hsf := Finset.mem_filter.mp hs
          have hs_deg := sum_three_eq_of_mem_support hF₁_hom hsf.1
          have ht_eq : t = Finsupp.equivFunOnFinite.symm fun k ↦ d - s k - m0 k :=
            Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht_mem)
          subst ht_eq
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
          have h0 := hsf.2 0; have h1 := hsf.2 1; have h2 := hsf.2 2
          rcases i with ⟨iv, hiv⟩; dsimp only at hi
          interval_cases iv
          · change (d - s 0 - m0 0) + m' ⟨0, hiv⟩ ≤ d'
            simp only [m', d', ↓reduceIte]; omega
          · change (d - s 1 - m0 1) + m' ⟨1, hiv⟩ ≤ d'
            simp only [m', d', ↓reduceIte, Nat.reduceEqDiff]; omega
          · change (d - s 2 - m0 2) + m' ⟨2, hiv⟩ ≤ d'
            simp only [m', d', ↓reduceIte, Nat.reduceEqDiff]; omega
        · have hge : 3 ≤ i.1 := not_lt.mp hi
          rw [stdCremonaPoints_of_ge q hge,
            show m' i = m₁ i by dsimp [m']; split_ifs <;> omega]
          exact hasProjMultiplicityAtLeast_cremonaStrictTransform_of_isInCoordTorus hF₁_hom hm0_vert
            hgt2d (htor_q i hge) (hF₁_mult i)
      have hsum' : 3 * d' ≤ ∑ i : Fin r, m' i := by
        let t3 : Finset (Fin r) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
        have hsplit : ∀ f : Fin r → ℕ,
            ∑ i : Fin r, f i =
              f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
                ∑ i ∈ Finset.univ \ t3, f i := fun f ↦ by
          rw [← Finset.sum_sdiff (Finset.subset_univ t3), add_comm]
          congr 1; simp [t3, Fin.ext_iff, add_assoc]
        have hrest : ∑ i ∈ Finset.univ \ t3, m' i = ∑ i ∈ Finset.univ \ t3, m₁ i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hnot := (Finset.mem_sdiff.mp hi).2
            have hge3 : 3 ≤ i.1 := by
              by_contra! hlt3
              rcases i with ⟨iv, hiv⟩; interval_cases iv <;> simp [t3] at hnot
            dsimp [m']; split_ifs <;> omega
        have hs1 := hsplit m₁
        have hs2 := hsplit m'
        have hm'0 : m' ⟨0, by omega⟩ = d - m0 1 - m0 2 := by simp [m']
        have hm'1 : m' ⟨1, by omega⟩ = d - m0 0 - m0 2 := by simp [m']
        have hm'2 : m' ⟨2, by omega⟩ = d - m0 0 - m0 1 := by simp [m']
        have hm0_def0 : m₁ ⟨0, by omega⟩ = m0 0 := rfl
        have hm0_def1 : m₁ ⟨1, by omega⟩ = m0 1 := rfl
        have hm0_def2 : m₁ ⟨2, by omega⟩ = m0 2 := rfl
        rw [hrest, hm'0, hm'1, hm'2] at hs2
        omega
      have hbot := ih d' hd'_lt (isInDelPezzoGeneralPosition_stdCremonaPoints hr3 hr8 hgp_q hstd_q)
        hd'_pos hsum'
      rw [hbot, Submodule.mem_bot] at hF'_mem
      exact hF'_mem

/-- For $r \le 8$, every positive-degree $(-1)$-class $\ell \in \mathcal{E}(r)$ has nonpositive
exceptional coordinates $\ell_2(i) \le 0$. -/
theorem nonpos_snd_of_isDelPezzoMinusOne_pos {r : ℕ} (hr8 : r ≤ 8)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) (hd1 : 1 ≤ ℓ.1) (i : Fin r) :
    ℓ.2 i ≤ 0 := by
  have hy_orth : ℓ - delPezzoExceptional r i ∈
      (delPezzoForm r).orthogonal (ℤ ∙ delPezzoCanonical r) := by
    rw [mem_orthogonal_span_canonical_iff, map_sub, hℓ.2,
      (isDelPezzoMinusOne_exceptional r i).2, sub_self]
  have hy_ne : ℓ - delPezzoExceptional r i ≠ 0 := fun h0 ↦ by
    have := congrArg Prod.fst (sub_eq_zero.mp h0)
    simp only [delPezzoExceptional_fst] at this; omega
  have hle := delPezzoForm_self_le_neg_two_of_mem_orthogonal hr8 hy_orth hy_ne
  have hpair : delPezzoForm r ℓ (delPezzoExceptional r i) = -ℓ.2 i := by
    rw [delPezzoForm_apply, delPezzoExceptional_fst, delPezzoExceptional_snd,
      Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hbi])
        (fun hx ↦ (hx (Finset.mem_univ i)).elim)]
    simp
  have hcomm : delPezzoForm r (delPezzoExceptional r i) ℓ = -ℓ.2 i := by
    rw [delPezzoForm_comm, hpair]
  simp only [map_sub, LinearMap.sub_apply, hℓ.1, (isDelPezzoMinusOne_exceptional r i).1,
    hpair, hcomm] at hle
  omega

/-- Every degree-$0$ Castelnuovo $(-1)$-class equals $E_i$ for some $i \in \mathrm{Fin}\,r$. -/
theorem exists_eq_delPezzoExceptional_of_fst_eq_zero {r : ℕ} {ℓ : ℤ × (Fin r → ℤ)}
    (hℓ : IsDelPezzoMinusOne r ℓ) (hd0 : ℓ.1 = 0) :
    ∃ i : Fin r, ℓ = delPezzoExceptional r i := by
  rcases ℓ with ⟨d, a⟩
  dsimp only at hd0; subst hd0
  obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoMinusOne hℓ
  have hsum2 : ∑ i : Fin r, a i ^ 2 = 1 := by omega
  obtain ⟨i, hi_ne⟩ : ∃ i : Fin r, a i ^ 2 ≠ 0 := by
    by_contra! h0; have := Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ h0 j; omega
  have hai_sq : a i ^ 2 = 1 := by
    have hle := Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i)
    have hpos : 0 < a i ^ 2 := sq_pos_of_ne_zero fun h ↦ hi_ne (by simp [h])
    omega
  have hrest0 : ∑ j ∈ Finset.univ.erase i, a j ^ 2 = 0 := by
    have hsp := Finset.add_sum_erase Finset.univ (fun j ↦ a j ^ 2) (Finset.mem_univ i)
    omega
  have ha_rest : ∀ j : Fin r, j ≠ i → a j = 0 := fun j hji ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (a k)).mp hrest0 j
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
  have hai : a i = 1 := by
    have hsp := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
    rw [Finset.sum_eq_zero fun j hj ↦ ha_rest j (Finset.mem_erase.mp hj).1, add_zero] at hsp
    omega
  refine ⟨i, Prod.ext rfl (funext fun j ↦ ?_)⟩
  by_cases hji : j = i
  · subst hji; simp [hai]
  · simp [hji, ha_rest j hji]

private lemma sum_neg_snd_toNat_of_isDelPezzoMinusOne {r : ℕ} (hr8 : r ≤ 8)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) (hd1 : 1 ≤ ℓ.1) :
    ∑ j : Fin r, (-ℓ.2 j).toNat = 3 * ℓ.1.toNat - 1 := by
  rcases ℓ with ⟨d, a⟩; dsimp only at hd1 ⊢
  obtain ⟨hs1, _⟩ := sum_and_sum_sq_of_isDelPezzoMinusOne hℓ
  have hz : ((∑ j : Fin r, (-a j).toNat : ℕ) : ℤ) = 3 * d - 1 := by
    push_cast
    have heq : ∀ j : Fin r, (((-a j).toNat : ℕ) : ℤ) = -a j := fun j ↦
      Int.toNat_of_nonneg (neg_nonneg.mpr (nonpos_snd_of_isDelPezzoMinusOne_pos hr8 hℓ hd1 j))
    simp_rw [heq, Finset.sum_neg_distrib, hs1]; ring
  omega

/-- Exactness of base-point multiplicities for $(-1)$-curves: for $r \le 8$, `pts` in del Pezzo
general position, $\ell \in \mathcal{E}(r)$ with $\ell_1 \ge 1$, and any nonzero
$F \in V_{\mathrm{pts}}(\ell_1, -\ell_2)$, $F$ cannot vanish to order $\ge -\ell_2(i) + 1$ at
`pts i`. -/
theorem not_hasProjMultiplicityAtLeast_succ_of_isDelPezzoMinusOne {r : ℕ} (hr8 : r ≤ 8)
    {pts : Fin r → ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) (hd1 : 1 ≤ ℓ.1)
    {F : MvPolynomial (Fin 3) ℂ}
    (hF : F ∈ polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat)) (hF0 : F ≠ 0)
    (i : Fin r) :
    ¬ HasProjMultiplicityAtLeast F (pts i) ((-ℓ.2 i).toNat + 1) := by
  intro hsucc
  let m' : Fin r → ℕ := Function.update (fun j ↦ (-ℓ.2 j).toNat) i ((-ℓ.2 i).toNat + 1)
  have hF' : F ∈ polyMultiplicitySpace pts ℓ.1.toNat m' := by
    obtain ⟨h1, h2⟩ := mem_polyMultiplicitySpace_iff.mp hF
    refine mem_polyMultiplicitySpace_iff.mpr ⟨h1, fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simpa [m'] using hsucc
    · simpa [m', hji] using h2 j
  have hsum_m := sum_neg_snd_toNat_of_isDelPezzoMinusOne hr8 hℓ hd1
  have hsum' : 3 * ℓ.1.toNat ≤ ∑ j : Fin r, m' j := by
    have hu : ∑ j : Fin r, m' j = (∑ j : Fin r, (-ℓ.2 j).toNat) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j ↦ (-ℓ.2 j).toNat) (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, m' j =
          ∑ j ∈ Finset.univ.erase i, (-ℓ.2 j).toNat :=
        Finset.sum_congr rfl fun j hj ↦ by simp [m', (Finset.mem_erase.mp hj).1]
      rw [hrest]; simp [m']; omega
    omega
  have hbot := polyMultiplicitySpace_eq_bot_of_three_mul_le_sum hr8 hgp (by omega) hsum'
  rw [hbot, Submodule.mem_bot] at hF'
  exact hF0 hF'

/-- Non-divisibility by coordinate linear forms $X_k$: when `pts 0, 1, 2` are the standard
coordinate vertices and both $\ell \in \mathcal{E}(r)$ and $s_{0,1,2}(\ell)$ have positive degree,
no nonzero $F \in V_{\mathrm{pts}}(\ell_1, -\ell_2)$ is divisible by $X_k$
($k \in \mathrm{Fin}\,3$). -/
theorem not_dvd_X_of_isDelPezzoMinusOne_stdThreePoints {r : ℕ} (hr3 : 3 ≤ r) (hr8 : r ≤ 8)
    {pts : Fin r → ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    (hstd : ∀ k : Fin 3, pts ⟨k.1, by omega⟩ = stdThreePoints k)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) (hd1 : 1 ≤ ℓ.1)
    (hd1' : 1 ≤ (delPezzoCremonaEquiv r hr3 ℓ).1)
    {F : MvPolynomial (Fin 3) ℂ}
    (hF : F ∈ polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat)) (hF0 : F ≠ 0)
    (k : Fin 3) :
    ¬ (MvPolynomial.X k ∣ F) := by
  rintro ⟨G, hFG⟩
  have hG0 : G ≠ 0 := fun h ↦ hF0 (by simp [hFG, h])
  obtain ⟨hF_hom, hF_mult⟩ := mem_polyMultiplicitySpace_iff.mp hF
  have hG_hom : G.IsHomogeneous (ℓ.1.toNat - 1) := by
    intro s hs
    have hxs : Finsupp.single k 1 + s ∈ F.support := by
      rw [MvPolynomial.mem_support_iff, hFG, MvPolynomial.X, MvPolynomial.coeff_monomial_mul,
        one_mul]
      exact hs
    have hdeg := hF_hom (MvPolynomial.mem_support_iff.mp hxs)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hdeg ⊢
    simp only [Finsupp.add_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_add_distrib,
      Finsupp.single_apply] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    have hsum1 : ∑ x : Fin 3, (if k = x then (1 : ℕ) else 0) = 1 := by simp [Finset.sum_ite_eq]
    rw [hsum1] at hdeg; omega
  have hnonpos := nonpos_snd_of_isDelPezzoMinusOne_pos hr8 hℓ hd1
  have hsum_m := sum_neg_snd_toNat_of_isDelPezzoMinusOne hr8 hℓ hd1
  rcases ℓ with ⟨d, a⟩; dsimp only at hd1 hd1' hF hF_hom hF_mult hG_hom hnonpos hsum_m
  let a₁ : Fin 3 := k.succAbove 0
  let a₂ : Fin 3 := k.succAbove 1
  have hka1 : k ≠ a₁ := (Fin.succAbove_ne k 0).symm
  have hka2 : k ≠ a₂ := (Fin.succAbove_ne k 1).symm
  have ha12 : a₁ ≠ a₂ := fun h ↦ absurd (Fin.succAbove_right_injective h) (by decide)
  let j₁ : Fin r := ⟨a₁.1, by omega⟩
  let j₂ : Fin r := ⟨a₂.1, by omega⟩
  have hj12 : j₁ ≠ j₂ := fun h ↦ ha12 (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
  let m : Fin r → ℕ := fun i ↦ (-a i).toNat
  change ∑ i : Fin r, m i = 3 * d.toNat - 1 at hsum_m
  let mG : Fin r → ℕ := fun i ↦ if i = j₁ ∨ i = j₂ then m i - 1 else m i
  have hG_mult : ∀ i : Fin r, HasProjMultiplicityAtLeast G (pts i) (mG i) := fun i ↦ by
    by_cases hi3 : i.1 < 3
    · let j : Fin 3 := ⟨i.1, hi3⟩
      have hij : i = ⟨j.1, by omega⟩ := rfl
      rw [hij, hstd j, hasProjMultiplicityAtLeast_stdThreePoints_iff hG_hom j]
      intro s hs
      have hxs : Finsupp.single k 1 + s ∈ F.support := by
        rw [MvPolynomial.mem_support_iff, hFG, MvPolynomial.X, MvPolynomial.coeff_monomial_mul,
          one_mul]
        exact MvPolynomial.mem_support_iff.mp hs
      have hle := (hasProjMultiplicityAtLeast_stdThreePoints_iff hF_hom j (m i)).mp
        (hstd j ▸ hij ▸ hF_mult i) (Finsupp.single k 1 + s) hxs
      rw [Finsupp.add_apply, Finsupp.single_apply] at hle
      have hs_le : s j ≤ d.toNat - 1 := by
        have hd' : s.degree = d.toNat - 1 := by
          rw [Finsupp.degree_eq_weight_one]; exact hG_hom (MvPolynomial.mem_support_iff.mp hs)
        rw [Finsupp.degree_eq_sum] at hd'
        exact (Finset.single_le_sum (f := fun x : Fin 3 ↦ s x) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)).trans hd'.le
      have hj_cases : j = k ∨ j = a₁ ∨ j = a₂ :=
        (by decide : ∀ x y : Fin 3, y = x ∨ y = x.succAbove 0 ∨ y = x.succAbove 1) k j
      rcases hj_cases with hjk | hja1 | hja2
      · have hne : ¬ (i = j₁ ∨ i = j₂) := by
          rintro (h | h)
          · exact hka1 (hjk.symm.trans
              (Fin.ext (congrArg (Fin.val : Fin r → ℕ) (hij.symm.trans h))))
          · exact hka2 (hjk.symm.trans
              (Fin.ext (congrArg (Fin.val : Fin r → ℕ) (hij.symm.trans h))))
        rw [hjk, ite_eq_left rfl] at hle
        rw [← hij, hjk, show mG i = m i by dsimp [mG]; exact ite_eq_right hne]
        omega
      · have hor : i = j₁ ∨ i = j₂ :=
          Or.inl (hij.trans (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) hja1)))
        rw [hja1] at hs_le
        rw [hja1, ite_eq_right hka1] at hle
        rw [← hij, hja1, show mG i = m i - 1 by dsimp [mG]; exact ite_eq_left hor]
        omega
      · have hor : i = j₁ ∨ i = j₂ :=
          Or.inr (hij.trans (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) hja2)))
        rw [hja2] at hs_le
        rw [hja2, ite_eq_right hka2] at hle
        rw [← hij, hja2, show mG i = m i - 1 by dsimp [mG]; exact ite_eq_left hor]
        omega
    · have hge3 : 3 ≤ i.1 := not_lt.mp hi3
      have hne : ¬ (i = j₁ ∨ i = j₂) := by
        rintro (h | h) <;>
          [have := congrArg (Fin.val : Fin r → ℕ) h;
           have := congrArg (Fin.val : Fin r → ℕ) h] <;>
          dsimp [j₁, j₂] at this <;> omega
      rw [show mG i = m i by dsimp [mG]; exact ite_eq_right hne]
      have htor := isInCoordTorus_of_isInDelPezzoGeneralPosition_stdThreePoints hr3 hgp hstd hge3
      have hXk_ne : MvPolynomial.eval (pts i).rep (MvPolynomial.X k) ≠ 0 := by
        rw [MvPolynomial.eval_X]; exact (isInCoordTorus_def _).mp htor k
      have hordF : (m i : ℕ∞) ≤ F.orderAt (pts i).rep := by
        have hm' := (hasProjMultiplicityAtLeast_iff_eval_rep hF_hom (pts i) (m i)).mp (hF_mult i)
        rw [MvPolynomial.le_orderAt_iff_eval_foldl_pderiv]
        intro l hl
        have hrev : ∀ xs : List (Fin 3), xs.foldl (fun q v ↦ MvPolynomial.pderiv v q) F =
            xs.reverse.foldr (fun v q ↦ MvPolynomial.pderiv v q) F := fun xs ↦ by
          induction xs using List.reverseRecOn with
          | nil => rfl
          | append_singleton xs v ih =>
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.reverse_append,
              List.reverse_singleton, List.singleton_append, List.foldr_cons, ih]
        rw [hrev]; exact hm' l.reverse (by simpa using hl)
      rw [hFG, MvPolynomial.orderAt_mul,
        MvPolynomial.orderAt_eq_zero_iff.mpr hXk_ne, zero_add] at hordF
      rw [hasProjMultiplicityAtLeast_iff_eval_rep hG_hom]
      intro l hl
      have hrev : ∀ xs : List (Fin 3), xs.foldr (fun v q ↦ MvPolynomial.pderiv v q) G =
          xs.reverse.foldl (fun q v ↦ MvPolynomial.pderiv v q) G := fun xs ↦ by
        induction xs with
        | nil => rfl
        | cons v xs ih =>
          rw [List.foldr_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
            List.foldl_nil, ih]
      rw [hrev]
      exact MvPolynomial.le_orderAt_iff_eval_foldl_pderiv.mp hordF l.reverse (by simpa using hl)
  rcases eq_or_lt_of_le hd1 with rfl | hd2
  · have hG_hom0 : G.IsHomogeneous 0 := by simpa using hG_hom
    have hG_C := eq_C_of_isHomogeneous_zero hG_hom0
    have hG_c0 : G.coeff 0 ≠ 0 := fun h ↦ hG0 (by rw [hG_C, h, map_zero])
    have hmG_zero : ∀ i : Fin r, mG i = 0 := fun i ↦ by
      by_contra hne
      have hv := (hasProjMultiplicityAtLeast_one_iff G (pts i)).mp
        ((hG_mult i).mono (Nat.pos_of_ne_zero hne))
      have hev := (projPolyVanishes_iff_eval_rep hG_hom0 (pts i)).mp hv
      rw [hG_C, MvPolynomial.eval_C] at hev; exact hG_c0 hev
    have hm_le1 : ∀ i : Fin r, m i ≤ if i = j₁ ∨ i = j₂ then 1 else 0 :=
      fun i ↦ by have := hmG_zero i; dsimp [mG] at this; split_ifs at this ⊢ <;> omega
    have hma1 : m j₁ = 1 := by
      have hle1 := hm_le1 j₁; simp only [true_or, ↓reduceIte] at hle1
      have hsum_other : ∑ i ∈ Finset.univ.erase j₁, m i ≤ 1 := by
        calc ∑ i ∈ Finset.univ.erase j₁, m i
            ≤ ∑ i ∈ Finset.univ.erase j₁, if i = j₂ then 1 else 0 :=
              Finset.sum_le_sum fun i hi ↦ by
                have hne : i ≠ j₁ := (Finset.mem_erase.mp hi).1
                simpa [hne] using hm_le1 i
          _ = 1 := by rw [Finset.sum_ite_eq']; simp [hj12.symm]
      have he := Finset.add_sum_erase Finset.univ m (Finset.mem_univ j₁)
      omega
    have hma2 : m j₂ = 1 := by
      have hle2 := hm_le1 j₂; simp only [or_true, ↓reduceIte] at hle2
      have hsum_other : ∑ i ∈ Finset.univ.erase j₂, m i ≤ 1 := by
        calc ∑ i ∈ Finset.univ.erase j₂, m i
            ≤ ∑ i ∈ Finset.univ.erase j₂, if i = j₁ then 1 else 0 :=
              Finset.sum_le_sum fun i hi ↦ by
                have hne : i ≠ j₂ := (Finset.mem_erase.mp hi).1
                simpa [hne] using hm_le1 i
          _ = 1 := by rw [Finset.sum_ite_eq']; simp [hj12]
      have he := Finset.add_sum_erase Finset.univ m (Finset.mem_univ j₂)
      omega
    have hform : delPezzoForm r (1, a) (cremonaRoot r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) =
        1 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ := by
      have hroot_lin : cremonaRoot r ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ =
          delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ -
            delPezzoExceptional r ⟨1, by omega⟩ - delPezzoExceptional r ⟨2, by omega⟩ := by
        ext; · simp
        · rename_i x; simp [cremonaRoot_snd, sub_eq_add_neg, add_assoc]
      have hE : ∀ x : Fin r, delPezzoForm r (1, a) (delPezzoExceptional r x) = -a x := fun x ↦ by
        rw [delPezzoForm_apply, delPezzoExceptional_fst, delPezzoExceptional_snd,
          Finset.sum_eq_single x (fun b _ hbx ↦ by simp [hbx])
            (fun hx ↦ (hx (Finset.mem_univ x)).elim)]
        simp
      rw [hroot_lin, map_sub, map_sub, map_sub, hE, hE, hE]; simp [delPezzoForm_apply]
    have ha_a1 : a j₁ = -1 := by have := hnonpos j₁; dsimp [m] at hma1; omega
    have ha_a2 : a j₂ = -1 := by have := hnonpos j₂; dsimp [m] at hma2; omega
    have hsum3 : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ ≤ -2 := by
      have h0 := hnonpos ⟨0, by omega⟩
      have h1 := hnonpos ⟨1, by omega⟩
      have h2 := hnonpos ⟨2, by omega⟩
      fin_cases k
      · rw [show j₁ = ⟨1, by omega⟩ from Fin.ext rfl] at ha_a1
        rw [show j₂ = ⟨2, by omega⟩ from Fin.ext rfl] at ha_a2; omega
      · rw [show j₁ = ⟨0, by omega⟩ from Fin.ext rfl] at ha_a1
        rw [show j₂ = ⟨2, by omega⟩ from Fin.ext rfl] at ha_a2; omega
      · rw [show j₁ = ⟨0, by omega⟩ from Fin.ext rfl] at ha_a1
        rw [show j₂ = ⟨1, by omega⟩ from Fin.ext rfl] at ha_a2; omega
    have hd1'_val : (delPezzoCremonaEquiv r hr3 (1, a)).1 =
        2 + a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ := by
      simp only [delPezzoCremonaEquiv_apply, cremonaReflection_apply, Prod.fst_add, Prod.smul_fst,
        cremonaRoot_fst, smul_eq_mul, mul_one, hform]
      ring
    omega
  · have hsum_mG : 3 * (d.toNat - 1) ≤ ∑ i : Fin r, mG i := by
      let t2 : Finset (Fin r) := {j₁, j₂}
      have hle : ∑ i : Fin r, m i ≤ (∑ i : Fin r, mG i) + 2 := by
        calc ∑ i : Fin r, m i
            ≤ ∑ i : Fin r, (mG i + if i ∈ t2 then 1 else 0) :=
              Finset.sum_le_sum fun i _ ↦ by
                dsimp [mG, t2]; by_cases h1 : i = j₁ <;>
                  by_cases h2 : i = j₂ <;> simp [h1, h2] <;> omega
          _ = (∑ i : Fin r, mG i) + ∑ i : Fin r, if i ∈ t2 then 1 else 0 :=
              Finset.sum_add_distrib
          _ = (∑ i : Fin r, mG i) + 2 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_pair hj12]
              rfl
      omega
    have hbot := polyMultiplicitySpace_eq_bot_of_three_mul_le_sum hr8 hgp (by omega) hsum_mG
    have hG_mem : G ∈ polyMultiplicitySpace pts (d.toNat - 1) mG :=
      mem_polyMultiplicitySpace_iff.mpr ⟨hG_hom, hG_mult⟩
    rw [hbot, Submodule.mem_bot] at hG_mem
    exact hG0 hG_mem

private lemma exists_nonzero_mem_polyMultiplicitySpace_of_isDelPezzoMinusOne {r : ℕ} (hr8 : r ≤ 8)
    {pts : Fin r → ℙ²} (hgp : IsInDelPezzoGeneralPosition pts)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) (hd1 : 1 ≤ ℓ.1) :
    ∃ F : MvPolynomial (Fin 3) ℂ,
      F ∈ polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat) ∧ F ≠ 0 := by
  have hfin := finrank_polyMultiplicitySpace_of_isDelPezzoMinusOne hr8 hgp hℓ hd1
  have hpos : 0 < Module.finrank ℂ
      (polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat)) := by omega
  have hnt : Nontrivial (polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat)) :=
    Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨F, hF⟩, hF0⟩ := exists_ne
    (0 : polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat))
  exact ⟨F, hF, fun h ↦ hF0 (Subtype.ext h)⟩

/-- Chosen nonzero homogeneous generator of the $1$-dimensional polynomial space
$V_{\mathrm{pts}}(\ell_1, -\ell_2)$ for a positive-degree $(-1)$-class $\ell \in \mathcal{E}(r)$. -/
noncomputable def delPezzoLinePoly {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r → ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) {ℓ : ℤ × (Fin r → ℤ)}
    (hℓ : IsDelPezzoMinusOne r ℓ) (hd1 : 1 ≤ ℓ.1) : MvPolynomial (Fin 3) ℂ :=
  (exists_nonzero_mem_polyMultiplicitySpace_of_isDelPezzoMinusOne hr8 hgp hℓ hd1).choose

/-- Membership of `delPezzoLinePoly` in `polyMultiplicitySpace`. -/
theorem delPezzoLinePoly_mem {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r → ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) {ℓ : ℤ × (Fin r → ℤ)}
    (hℓ : IsDelPezzoMinusOne r ℓ) (hd1 : 1 ≤ ℓ.1) :
    delPezzoLinePoly hr8 hgp hℓ hd1 ∈
      polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat) :=
  (exists_nonzero_mem_polyMultiplicitySpace_of_isDelPezzoMinusOne hr8 hgp hℓ hd1).choose_spec.1

/-- Nonzeroness of `delPezzoLinePoly`. -/
theorem delPezzoLinePoly_ne_zero {r : ℕ} (hr8 : r ≤ 8) {pts : Fin r → ℙ²}
    (hgp : IsInDelPezzoGeneralPosition pts) {ℓ : ℤ × (Fin r → ℤ)}
    (hℓ : IsDelPezzoMinusOne r ℓ) (hd1 : 1 ≤ ℓ.1) :
    delPezzoLinePoly hr8 hgp hℓ hd1 ≠ 0 :=
  (exists_nonzero_mem_polyMultiplicitySpace_of_isDelPezzoMinusOne hr8 hgp hℓ hd1).choose_spec.2

/-- Any two nonzero elements of `polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat)`
for $\ell \in \mathcal{E}(r)$ ($\ell_1 \ge 1$) are nonzero scalar multiples of each other. -/
theorem exists_smul_eq_of_mem_polyMultiplicitySpace_minusOne {r : ℕ} (hr8 : r ≤ 8)
    {pts : Fin r → ℙ²} (hgp : IsInDelPezzoGeneralPosition pts) {ℓ : ℤ × (Fin r → ℤ)}
    (hℓ : IsDelPezzoMinusOne r ℓ) (hd1 : 1 ≤ ℓ.1) {F G : MvPolynomial (Fin 3) ℂ}
    (hF : F ∈ polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat)) (hF0 : F ≠ 0)
    (hG : G ∈ polyMultiplicitySpace pts ℓ.1.toNat (fun i ↦ (-ℓ.2 i).toNat)) (hG0 : G ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ c • F = G := by
  have hfin := finrank_polyMultiplicitySpace_of_isDelPezzoMinusOne hr8 hgp hℓ hd1
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hfin.le
  obtain ⟨a, ha⟩ := hv ⟨F, hF⟩
  obtain ⟨b, hb⟩ := hv ⟨G, hG⟩
  have ha0 : a ≠ 0 := fun h ↦ hF0 (by
    have := congrArg Subtype.val ha; rw [h, zero_smul] at this; exact this.symm)
  have hb0 : b ≠ 0 := fun h ↦ hG0 (by
    have := congrArg Subtype.val hb; rw [h, zero_smul] at this; exact this.symm)
  refine ⟨b * a⁻¹, mul_ne_zero hb0 (inv_ne_zero ha0), ?_⟩
  have hFa : F = a • v.1 := (congrArg Subtype.val ha).symm
  have hGb : G = b • v.1 := (congrArg Subtype.val hb).symm
  rw [hFa, hGb, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one]

end MultiplicityVanishing

end AlgebraicGeometry
