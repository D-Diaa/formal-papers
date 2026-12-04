module

public import PaperLib.AlgebraicGeometry.FlagVarieties.ParabolicBruhat
public import TauCeti.GroupTheory.Coxeter.DemazureProduct
public import TauCeti.GroupTheory.Coxeter.LongestElement

import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Parabolic $0$-Hecke Actions, Bott--Samelson Closures, and Colors of Flag Varieties

Parabolic $0$-Hecke actions on minimal coset representatives $W^J$ of a Coxeter system,
Demazure's Bott--Samelson closure formula on partial flag spaces $G / P_J$ of a Tits system, and
longest-element opposition and codimension-one Schubert colors in the boundary of the open Borel
cell.

## Main declarations

- `CoxeterSystem.demazureStep`, `CoxeterSystem.parabolicDemazureStep`,
  `CoxeterSystem.parabolicDemazureProd`, `CoxeterSystem.minimalCosetRep_demazureStep`,
  `CoxeterSystem.parabolicDemazureProd_eq_minimalCosetRep_demazureProd`,
  `CoxeterSystem.parabolicDemazureStep_idem`, `CoxeterSystem.foldr_parabolicDemazureStep_braidWord`,
  `CoxeterSystem.BraidEquivalent.foldr_parabolicDemazureStep_eq`,
  `CoxeterSystem.IsMinimalCosetRep.bruhatLE_parabolicDemazureStep`.
- `TauCeti.TitsSystem.parabolicSchubertVariety`, `TauCeti.TitsSystem.parabolicLongest`,
  `TauCeti.TitsSystem.colorRep`, `TauCeti.TitsSystem.schubertColor`,
  `TauCeti.TitsSystem.parabolicSchubertVariety_tfae`,
  `TauCeti.TitsSystem.image_mk_rankOneParabolicProd_mul_eq_parabolicSchubertVariety`,
  `TauCeti.TitsSystem.standardParabolic_singleton_smul_parabolicSchubertVariety`,
  `TauCeti.TitsSystem.isMinimalCosetRep_simple_iff`,
  `TauCeti.TitsSystem.simpleNotMemEquivLengthOne`, `TauCeti.TitsSystem.oppositionEquiv`,
  `TauCeti.TitsSystem.parabolicSchubertVariety_parabolicLongest`,
  `TauCeti.TitsSystem.minimalCosetRepCovBy_colorRep_parabolicLongest`,
  `TauCeti.TitsSystem.compl_parabolicSchubertCell_parabolicLongest`,
  `TauCeti.TitsSystem.standardParabolic_singleton_smul_schubertColor_eq_univ_iff`,
  `TauCeti.nontrivial_and_schubertColor_gl2Rat`.
-/

@[expose] public section

open scoped Pointwise

/-! ### Left $0$-Hecke step, parabolic Demazure operators, and Deodhar equivariance -/

namespace CoxeterSystem
section ParabolicDemazure

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **left $0$-Hecke step** $i \star w$ on a Coxeter system. -/
noncomputable def demazureStep (i : B) (w : W) : W :=
  have := Classical.propDecidable (cs.IsLeftDescent w i)
  if cs.IsLeftDescent w i then w else cs.simple i * w

/-- Definitional unfolding lemma for `CoxeterSystem.demazureStep`. -/
theorem demazureStep_def (i : B) (w : W) : cs.demazureStep i w =
      (have := Classical.propDecidable (cs.IsLeftDescent w i)
      if cs.IsLeftDescent w i then w else cs.simple i * w) := rfl

/-- If `i` is a left descent of `w`, then the left $0$-Hecke step fixes `w`. -/
@[simp, grind =] theorem demazureStep_of_isLeftDescent {i : B} {w : W} (h : cs.IsLeftDescent w i) :
    cs.demazureStep i w = w := by classical exact demazureStep_def cs i w ▸ ite_eq_left h

/-- If `i` is not a left descent of `w`, then the left $0$-Hecke step multiplies `w` on the left by
`cs.simple i`. -/
@[simp, grind =] theorem demazureStep_of_not_isLeftDescent {i : B} {w : W}
    (h : ¬ cs.IsLeftDescent w i) : cs.demazureStep i w = cs.simple i * w := by
  classical exact demazureStep_def cs i w ▸ ite_eq_right h

/-- Applying the left $0$-Hecke step `i` to the identity yields `cs.simple i`. -/
@[simp, grind =] theorem demazureStep_one (i : B) : cs.demazureStep i 1 = cs.simple i := by
  rw [cs.demazureStep_of_not_isLeftDescent (cs.not_isLeftDescent_one i), mul_one]

/-- Prepending a letter to `CoxeterSystem.demazureProd` applies `CoxeterSystem.demazureStep`. -/
@[simp] theorem demazureProd_cons_eq_demazureStep (i : B) (ω : List B) :
    cs.demazureProd (i :: ω) = cs.demazureStep i (cs.demazureProd ω) := by
  by_cases h : cs.IsLeftDescent (cs.demazureProd ω) i
  · rw [cs.demazureProd_cons_of_isLeftDescent h, cs.demazureStep_of_isLeftDescent h]
  · rw [cs.demazureProd_cons_of_not_isLeftDescent h, cs.demazureStep_of_not_isLeftDescent h]

/-- Each left $0$-Hecke step operator $i \star -$ is idempotent on $W$. -/
@[simp, grind =] theorem demazureStep_idem (i : B) (w : W) :
    cs.demazureStep i (cs.demazureStep i w) = cs.demazureStep i w := by
  by_cases h : cs.IsLeftDescent w i
  · rw [cs.demazureStep_of_isLeftDescent h, cs.demazureStep_of_isLeftDescent h]
  · rw [cs.demazureStep_of_not_isLeftDescent h]; exact cs.demazureStep_of_isLeftDescent
      (by rwa [cs.isLeftDescent_iff_not_isLeftDescent_mul, cs.simple_mul_simple_cancel_left])

/-- The **parabolic Demazure step** $i \star_J u \coloneqq \mathrm{proj}_J(i \star
\mathrm{proj}_J(u))$. -/
noncomputable def parabolicDemazureStep (J : Set B) (i : B) (u : W) : W :=
  cs.minimalCosetRep J (cs.demazureStep i (cs.minimalCosetRep J u))

/-- Definitional unfolding lemma for `CoxeterSystem.parabolicDemazureStep`. -/
theorem parabolicDemazureStep_def (J : Set B) (i : B) (u : W) : cs.parabolicDemazureStep J i u =
      cs.minimalCosetRep J (cs.demazureStep i (cs.minimalCosetRep J u)) := rfl

/-- Iterated parabolic $0$-Hecke word action $\delta_J(\omega) \in W^J$ from $1 \in W^J$. -/
noncomputable def parabolicDemazureProd (cs : CoxeterSystem M W) (J : Set B) : List B → W
  | [] => 1
  | i :: ω => cs.parabolicDemazureStep J i (parabolicDemazureProd cs J ω)

/-- `CoxeterSystem.parabolicDemazureProd` folds `CoxeterSystem.parabolicDemazureStep` from $1$. -/
theorem parabolicDemazureProd_def (J : Set B) (ω : List B) :
    cs.parabolicDemazureProd J ω = ω.foldr (cs.parabolicDemazureStep J) 1 := by
  induction ω with
  | nil => rfl
  | cons i ω ih => rw [parabolicDemazureProd, List.foldr_cons, ih]

/-- The parabolic Demazure product of the empty word is `1`. -/
@[simp, grind =] theorem parabolicDemazureProd_nil (J : Set B) :
    cs.parabolicDemazureProd J [] = 1 := rfl

/-- Prepending `i` to a word applies `CoxeterSystem.parabolicDemazureStep J i` to its parabolic
Demazure product. -/
@[simp, grind =] theorem parabolicDemazureProd_cons (J : Set B) (i : B) (ω : List B) :
    cs.parabolicDemazureProd J (i :: ω) =
      cs.parabolicDemazureStep J i (cs.parabolicDemazureProd J ω) := rfl

/-- Every parabolic Demazure step lands in minimal coset representatives $W^J$. -/
theorem isMinimalCosetRep_parabolicDemazureStep (J : Set B) (i : B) (u : W) :
    cs.IsMinimalCosetRep J (cs.parabolicDemazureStep J i u) :=
  cs.isMinimalCosetRep_minimalCosetRep J _

/-- Every parabolic Demazure product $\delta_J(\omega)$ is a minimal coset representative in
$W^J$. -/
theorem isMinimalCosetRep_parabolicDemazureProd (J : Set B) (ω : List B) :
    cs.IsMinimalCosetRep J (cs.parabolicDemazureProd J ω) := by
  cases ω with
  | nil => exact cs.isMinimalCosetRep_one J
  | cons i ω => exact cs.isMinimalCosetRep_parabolicDemazureStep J i _

/-- On any minimal coset representative $u \in W^J$, $i \star_J u = \mathrm{proj}_J(i \star u)$. -/
theorem IsMinimalCosetRep.parabolicDemazureStep_eq {J : Set B} {u : W}
    (hu : cs.IsMinimalCosetRep J u) (i : B) :
    cs.parabolicDemazureStep J i u = cs.minimalCosetRep J (cs.demazureStep i u) := by
  rw [parabolicDemazureStep_def, hu.minimalCosetRep_eq cs]

/-- **Deodhar evaluation, descent branch**: if $u \in W^J$ and $\ell(s_i u) < \ell(u)$, then $s_i u
\in W^J$ and $i \star_J u = u$. -/
theorem IsMinimalCosetRep.parabolicDemazureStep_of_isLeftDescent {J : Set B} {u : W}
    (hu : cs.IsMinimalCosetRep J u) {i : B} (hi : cs.IsLeftDescent u i) :
    cs.IsMinimalCosetRep J (cs.simple i * u) ∧ cs.parabolicDemazureStep J i u = u :=
  ⟨hu.simple_mul_of_isLeftDescent cs hi, by
    rw [hu.parabolicDemazureStep_eq cs, cs.demazureStep_of_isLeftDescent hi,
      hu.minimalCosetRep_eq cs]⟩

/-- **Deodhar evaluation, minimal ascent branch**: if $u \in W^J$, $\ell(u) \le \ell(s_i u)$, and
$s_i u \in W^J$, then $i \star_J u = s_i u$ and $\ell(i \star_J u) = \ell(u) + 1$. -/
theorem IsMinimalCosetRep.parabolicDemazureStep_of_not_isLeftDescent_of_min
    {J : Set B} {u : W} (hu : cs.IsMinimalCosetRep J u) {i : B}
    (hi : ¬ cs.IsLeftDescent u i) (hmin : cs.IsMinimalCosetRep J (cs.simple i * u)) :
    cs.parabolicDemazureStep J i u = cs.simple i * u ∧
      cs.length (cs.parabolicDemazureStep J i u) = cs.length u + 1 := by
  have hstep : cs.parabolicDemazureStep J i u = cs.simple i * u := by
    rw [hu.parabolicDemazureStep_eq cs, cs.demazureStep_of_not_isLeftDescent hi,
      hmin.minimalCosetRep_eq cs]
  exact ⟨hstep, hstep ▸ cs.not_isLeftDescent_iff.mp hi⟩

/-- **Deodhar evaluation, non-minimal ascent branch**: if $u \in W^J$, $\ell(u) \le \ell(s_i u)$,
and $s_i u \notin W^J$, then $s_i u = u s_j$ for some $j \in J$ and $i \star_J u = u$. -/
theorem IsMinimalCosetRep.parabolicDemazureStep_of_not_isLeftDescent_of_not_min
    {J : Set B} {u : W} (hu : cs.IsMinimalCosetRep J u) {i : B}
    (hi : ¬ cs.IsLeftDescent u i) (hmin : ¬ cs.IsMinimalCosetRep J (cs.simple i * u)) :
    (∃ j ∈ J, cs.simple i * u = u * cs.simple j) ∧ cs.parabolicDemazureStep J i u = u := by
  have hex := (hu.simple_mul_or_exists_eq_mul_simple cs i).resolve_left hmin
  refine ⟨hex, ?_⟩
  obtain ⟨j, hj, heq⟩ := hex
  rw [hu.parabolicDemazureStep_eq cs, cs.demazureStep_of_not_isLeftDescent hi, heq]
  refine (cs.eq_minimalCosetRep_iff.mpr ⟨hu, ?_⟩).symm
  have hmem : (u * cs.simple j)⁻¹ * u = (cs.simple j)⁻¹ := by group
  rw [hmem, cs.inv_simple]; exact cs.simple_mem_parabolic hj

/-- **Parabolic $0$-Hecke equivariance**: $\mathrm{proj}_J(i \star w) = i \star_J
\mathrm{proj}_J(w)$. -/
@[simp] theorem minimalCosetRep_demazureStep (J : Set B) (i : B) (w : W) :
    cs.minimalCosetRep J (cs.demazureStep i w) =
      cs.parabolicDemazureStep J i (cs.minimalCosetRep J w) := by
  set u := cs.minimalCosetRep J w
  have hu : cs.IsMinimalCosetRep J u := cs.isMinimalCosetRep_minimalCosetRep J w
  let v := u⁻¹ * w
  have hv : v ∈ cs.parabolic J := by simpa [u, v] using inv_mem (cs.inv_mul_minimalCosetRep_mem J w)
  have hw : w = u * v := by simp [v]
  have hlen_w : cs.length w = cs.length u + cs.length v :=
    hw ▸ cs.length_mul_of_isMinimalCosetRep hu hv
  rw [hu.parabolicDemazureStep_eq cs]
  by_cases hi : cs.IsLeftDescent u i
  · have hlen_sw : cs.length (cs.simple i * w) = cs.length (cs.simple i * u) + cs.length v := by
      rw [hw, ← mul_assoc]
      exact cs.length_mul_of_isMinimalCosetRep (hu.simple_mul_of_isLeftDescent cs hi) hv
    have hi_w : cs.IsLeftDescent w i :=
      cs.isLeftDescent_iff.mpr (by have := cs.isLeftDescent_iff.mp hi; omega)
    rw [cs.demazureStep_of_isLeftDescent hi_w, cs.demazureStep_of_isLeftDescent hi,
      hu.minimalCosetRep_eq cs]
  · by_cases hmin : cs.IsMinimalCosetRep J (cs.simple i * u)
    · have hlen_sw : cs.length (cs.simple i * w) = cs.length (cs.simple i * u) + cs.length v := by
        rw [hw, ← mul_assoc]; exact cs.length_mul_of_isMinimalCosetRep hmin hv
      have hni_w : ¬ cs.IsLeftDescent w i :=
        cs.not_isLeftDescent_iff.mpr (by have := cs.not_isLeftDescent_iff.mp hi; omega)
      rw [cs.demazureStep_of_not_isLeftDescent hni_w, cs.demazureStep_of_not_isLeftDescent hi,
        hmin.minimalCosetRep_eq cs]
      refine (cs.eq_minimalCosetRep_iff.mpr ⟨hmin, ?_⟩).symm
      have hmem : (cs.simple i * (u * v))⁻¹ * (cs.simple i * u) = v⁻¹ := by group
      exact hw ▸ hmem ▸ inv_mem hv
    · obtain ⟨j, hj, heq⟩ :=
        (hu.parabolicDemazureStep_of_not_isLeftDescent_of_not_min cs hi hmin).1
      have hstep_u : cs.minimalCosetRep J (cs.demazureStep i u) = u := by
        rw [← hu.parabolicDemazureStep_eq cs]
        exact (hu.parabolicDemazureStep_of_not_isLeftDescent_of_not_min cs hi hmin).2
      rw [hstep_u]
      by_cases hi_w : cs.IsLeftDescent w i
      · rw [cs.demazureStep_of_isLeftDescent hi_w]
      · rw [cs.demazureStep_of_not_isLeftDescent hi_w]
        refine (cs.eq_minimalCosetRep_iff.mpr ⟨hu, ?_⟩).symm
        have hsw : cs.simple i * w = u * (cs.simple j * v) := by
          rw [hw, ← mul_assoc, heq, mul_assoc]
        have hmem : (u * (cs.simple j * v))⁻¹ * u = (cs.simple j * v)⁻¹ := by group
        exact hsw ▸ hmem ▸ inv_mem (mul_mem (cs.simple_mem_parabolic hj) hv)

/-- **Word equivariance**: $\delta_J(\omega) = \mathrm{proj}_J(\delta(\omega))$ for all $\omega$. -/
theorem parabolicDemazureProd_eq_minimalCosetRep_demazureProd (J : Set B) (ω : List B) :
    cs.parabolicDemazureProd J ω = cs.minimalCosetRep J (cs.demazureProd ω) := by
  induction ω with
  | nil => rw [parabolicDemazureProd_nil, demazureProd_nil,
    (cs.isMinimalCosetRep_one J).minimalCosetRep_eq cs]
  | cons i ω ih => rw [parabolicDemazureProd_cons, ih, ← minimalCosetRep_demazureStep,
    demazureProd_cons_eq_demazureStep]

/-- **Idempotence** of the parabolic Demazure step: $i \star_J (i \star_J u) = i \star_J u$. -/
@[simp, grind =] theorem parabolicDemazureStep_idem (J : Set B) (i : B) (u : W) :
    cs.parabolicDemazureStep J i (cs.parabolicDemazureStep J i u) =
      cs.parabolicDemazureStep J i u := by
  rw [cs.parabolicDemazureStep_def J i u, ← cs.minimalCosetRep_demazureStep, cs.demazureStep_idem]

private theorem foldr_demazureStep_eq_demazureProd_append (ω : List B) {τ : List B} {w : W}
    (hτ : cs.IsReduced τ) (hw : cs.wordProd τ = w) :
    ω.foldr cs.demazureStep w = cs.demazureProd (ω ++ τ) := by
  induction ω with
  | nil => simp only [List.foldr_nil, List.nil_append, cs.demazureProd_eq_wordProd_of_isReduced hτ,
    hw]
  | cons i ω ih =>
    rw [List.foldr_cons, List.cons_append, cs.demazureProd_cons_eq_demazureStep, ih]

private theorem foldr_parabolicDemazureStep_eq_minimalCosetRep (J : Set B) (ω : List B) (w : W) :
    ω.foldr (cs.parabolicDemazureStep J) (cs.minimalCosetRep J w) =
      cs.minimalCosetRep J (ω.foldr cs.demazureStep w) := by
  induction ω with
  | nil => rfl
  | cons i ω ih => rw [List.foldr_cons, List.foldr_cons, ih, cs.minimalCosetRep_demazureStep]

private theorem bruhatLE_demazureProd_braidWord_append (i j : B) (τ : List B) :
    cs.BruhatLE (cs.demazureProd (braidWord M i j ++ τ))
      (cs.demazureProd (braidWord M j i ++ τ)) := by
  rw [cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq]
  obtain ⟨σ, hσsub, _, hσprod⟩ :=
    cs.exists_sublist_isReduced_wordProd_eq_demazureProd (braidWord M i j ++ τ)
  obtain ⟨σ₁, σ₂, rfl, hσ₁, hσ₂⟩ := List.sublist_append_iff.mp hσsub
  have hle : cs.BruhatLE (cs.wordProd σ₁) (cs.wordProd (braidWord M j i)) := by
    rw [← cs.wordProd_braidWord_eq i j]
    exact cs.bruhatLE_wordProd_of_sublist (cs.isReduced_braidWord i j) hσ₁
  obtain ⟨ρ₁, hρ₁, hρ₁prod⟩ := hle.exists_sublist_wordProd_eq (braidWord M j i) rfl
  exact ⟨ρ₁ ++ σ₂, List.Sublist.append hρ₁ hσ₂, by
    rw [cs.wordProd_append, hρ₁prod, ← cs.wordProd_append, hσprod]⟩

/-- Left $0$-Hecke step operators satisfy the Coxeter braid relation along `braidWord M i j`. -/
theorem foldr_demazureStep_braidWord (i j : B) (w : W) :
    (braidWord M i j).foldr cs.demazureStep w = (braidWord M j i).foldr cs.demazureStep w := by
  obtain ⟨τ, hτ, hw⟩ := cs.exists_isReduced w
  rw [cs.foldr_demazureStep_eq_demazureProd_append (braidWord M i j) hτ hw.symm,
    cs.foldr_demazureStep_eq_demazureProd_append (braidWord M j i) hτ hw.symm]
  exact (cs.bruhatLE_demazureProd_braidWord_append i j τ).antisymm
    (cs.bruhatLE_demazureProd_braidWord_append j i τ)

/-- **Parabolic braid relation**: for any $i, j \in B$ and any $u \in W^J$, acting along `braidWord
M i j` and `braidWord M j i` via `CoxeterSystem.parabolicDemazureStep` agrees. -/
theorem foldr_parabolicDemazureStep_braidWord (J : Set B) (i j : B) {u : W}
    (hu : cs.IsMinimalCosetRep J u) :
    (braidWord M i j).foldr (cs.parabolicDemazureStep J) u =
      (braidWord M j i).foldr (cs.parabolicDemazureStep J) u := by
  nth_rw 1 [← hu.minimalCosetRep_eq cs]; nth_rw 2 [← hu.minimalCosetRep_eq cs]
  rw [cs.foldr_parabolicDemazureStep_eq_minimalCosetRep,
    cs.foldr_parabolicDemazureStep_eq_minimalCosetRep, cs.foldr_demazureStep_braidWord]

/-- Braid-equivalent words induce identical iterated left $0$-Hecke actions on $W$. -/
theorem BraidEquivalent.foldr_demazureStep_eq {ω ω' : List B} (h : BraidEquivalent M ω ω')
    (w : W) : ω.foldr cs.demazureStep w = ω'.foldr cs.demazureStep w := by
  refine h.induction_on (P := fun a b ↦ a.foldr cs.demazureStep w = b.foldr cs.demazureStep w)
    (fun hm ↦ ?_) (fun _ ↦ rfl) Eq.symm Eq.trans
  cases hm with
  | mk pre suf i j => simp only [List.foldr_append, cs.foldr_demazureStep_braidWord i j]

/-- **Braid invariance of parabolic $0$-Hecke actions**: braid-equivalent words act identically via
`CoxeterSystem.parabolicDemazureStep` on every minimal coset representative $u \in W^J$. -/
theorem BraidEquivalent.foldr_parabolicDemazureStep_eq {J : Set B} {ω ω' : List B}
    (h : BraidEquivalent M ω ω') {u : W} (hu : cs.IsMinimalCosetRep J u) :
    ω.foldr (cs.parabolicDemazureStep J) u = ω'.foldr (cs.parabolicDemazureStep J) u := by
  nth_rw 1 [← hu.minimalCosetRep_eq cs]; nth_rw 2 [← hu.minimalCosetRep_eq cs]
  rw [cs.foldr_parabolicDemazureStep_eq_minimalCosetRep,
    cs.foldr_parabolicDemazureStep_eq_minimalCosetRep, h.foldr_demazureStep_eq cs]

/-- Braid-equivalent words have equal parabolic Demazure products $\delta_J(\omega) =
\delta_J(\omega')$. -/
theorem BraidEquivalent.parabolicDemazureProd_eq {J : Set B} {ω ω' : List B}
    (h : BraidEquivalent M ω ω') :
    cs.parabolicDemazureProd J ω = cs.parabolicDemazureProd J ω' := by
  rw [cs.parabolicDemazureProd_def, cs.parabolicDemazureProd_def]
  exact h.foldr_parabolicDemazureStep_eq cs (cs.isMinimalCosetRep_one J)

/-- **Bruhat monotonicity** of the parabolic Demazure step: $u \le i \star_J u$ for $u \in W^J$. -/
theorem IsMinimalCosetRep.bruhatLE_parabolicDemazureStep {J : Set B} {u : W}
    (hu : cs.IsMinimalCosetRep J u) (i : B) : cs.BruhatLE u (cs.parabolicDemazureStep J i u) := by
  rw [hu.parabolicDemazureStep_eq cs]
  by_cases hi : cs.IsLeftDescent u i
  · rw [cs.demazureStep_of_isLeftDescent hi, hu.minimalCosetRep_eq cs]
  · rw [cs.demazureStep_of_not_isLeftDescent hi]
    simpa only [hu.minimalCosetRep_eq cs] using (cs.bruhatStep_simple_mul (w := u) i
      (by have := cs.not_isLeftDescent_iff.mp hi; omega)).bruhatLE.minimalCosetRep J

end ParabolicDemazure
end CoxeterSystem

/-! ### Parabolic Schubert varieties, Bott--Samelson closures, and colors on $G / P_J$ -/

namespace TauCeti.TitsSystem

universe u

variable {G : Type u} [Group G] (T : TitsSystem G)

/-- The **parabolic Schubert variety** $X_w^{P_J} \subseteq G / P_J$. -/
noncomputable def parabolicSchubertVariety (J : Set T.simple) (w : T.WeylGroup) :
    Set (G ⧸ T.standardParabolic J) :=
  ⋃ (u) (_ : T.coxeterSystem.IsMinimalCosetRep J u)
    (_ : T.coxeterSystem.BruhatLE u (T.coxeterSystem.minimalCosetRep J w)),
    T.parabolicSchubertCell J u

/-- Definitional unfolding lemma for `TauCeti.TitsSystem.parabolicSchubertVariety`. -/
theorem parabolicSchubertVariety_def (J : Set T.simple) (w : T.WeylGroup) :
    T.parabolicSchubertVariety J w = ⋃ (u) (_ : T.coxeterSystem.IsMinimalCosetRep J u)
      (_ : T.coxeterSystem.BruhatLE u (T.coxeterSystem.minimalCosetRep J w)),
      T.parabolicSchubertCell J u := rfl

/-- An element of $G / P_J$ lies in $X_w^{P_J}$ if and only if it belongs to $C_u^{P_J}$ for some
$u \in W^J$ with $u \le \mathrm{proj}_J(w)$. -/
@[simp, grind =] theorem mem_parabolicSchubertVariety_iff {J : Set T.simple} {w : T.WeylGroup}
    {x : G ⧸ T.standardParabolic J} :
    x ∈ T.parabolicSchubertVariety J w ↔
      ∃ u : T.WeylGroup, T.coxeterSystem.IsMinimalCosetRep J u ∧
        T.coxeterSystem.BruhatLE u (T.coxeterSystem.minimalCosetRep J w) ∧
        x ∈ T.parabolicSchubertCell J u := by
  simp only [parabolicSchubertVariety_def, Set.mem_iUnion, exists_prop]

/-- The **parabolic longest-element representative** $w_0^J \coloneqq \mathrm{proj}_J(w_0)$. -/
noncomputable def parabolicLongest (J : Set T.simple) (w₀ : T.WeylGroup) : T.WeylGroup :=
  T.coxeterSystem.minimalCosetRep J w₀

/-- Definitional unfolding lemma for `TauCeti.TitsSystem.parabolicLongest`. -/
theorem parabolicLongest_def (J : Set T.simple) (w₀ : T.WeylGroup) :
    T.parabolicLongest J w₀ = T.coxeterSystem.minimalCosetRep J w₀ := rfl

/-- The parabolic longest-element representative $w_0^J$ belongs to $W^J$. -/
theorem isMinimalCosetRep_parabolicLongest (J : Set T.simple) (w₀ : T.WeylGroup) :
    T.coxeterSystem.IsMinimalCosetRep J (T.parabolicLongest J w₀) :=
  T.coxeterSystem.isMinimalCosetRep_minimalCosetRep J w₀

/-- The **color representative** $c_s^J \coloneqq \mathrm{proj}_J(w_0 s) \in W^J$. -/
noncomputable def colorRep (J : Set T.simple) (w₀ : T.WeylGroup) (s : T.simple) : T.WeylGroup :=
  T.coxeterSystem.minimalCosetRep J (w₀ * (s : T.WeylGroup))

/-- Definitional unfolding lemma for `TauCeti.TitsSystem.colorRep`. -/
theorem colorRep_def (J : Set T.simple) (w₀ : T.WeylGroup) (s : T.simple) :
    T.colorRep J w₀ s = T.coxeterSystem.minimalCosetRep J (w₀ * (s : T.WeylGroup)) := rfl

/-- Every color representative $c_s^J$ belongs to $W^J$. -/
theorem isMinimalCosetRep_colorRep (J : Set T.simple) (w₀ : T.WeylGroup) (s : T.simple) :
    T.coxeterSystem.IsMinimalCosetRep J (T.colorRep J w₀ s) :=
  T.coxeterSystem.isMinimalCosetRep_minimalCosetRep J _

/-- The **Schubert color** $D_s^J \coloneqq X_{c_s^J}^{P_J} \subseteq G / P_J$. -/
noncomputable def schubertColor (J : Set T.simple) (w₀ : T.WeylGroup) (s : T.simple) :
    Set (G ⧸ T.standardParabolic J) :=
  T.parabolicSchubertVariety J (T.colorRep J w₀ s)

/-- Definitional unfolding lemma for `TauCeti.TitsSystem.schubertColor`. -/
theorem schubertColor_def (J : Set T.simple) (w₀ : T.WeylGroup) (s : T.simple) :
    T.schubertColor J w₀ s = T.parabolicSchubertVariety J (T.colorRep J w₀ s) := rfl

/-- Every parabolic Schubert cell $C_w^{P_J}$ is $B$-invariant under left translation. -/
theorem smul_mem_parabolicSchubertCell {J : Set T.simple} {w : T.WeylGroup} {b : G}
    (hb : b ∈ T.subgroupB) {x : G ⧸ T.standardParabolic J}
    (hx : x ∈ T.parabolicSchubertCell J w) : b • x ∈ T.parabolicSchubertCell J w := by
  rcases hx with ⟨g, hg, rfl⟩
  exact ⟨b * g, T.subgroupB_mul_bruhatCell w ▸ Set.mul_mem_mul hb hg, rfl⟩

/-- Every parabolic Schubert variety $X_w^{P_J}$ is $B$-invariant under left translation. -/
theorem smul_mem_parabolicSchubertVariety {J : Set T.simple} {w : T.WeylGroup} {b : G}
    (hb : b ∈ T.subgroupB) {x : G ⧸ T.standardParabolic J}
    (hx : x ∈ T.parabolicSchubertVariety J w) : b • x ∈ T.parabolicSchubertVariety J w := by
  rcases T.mem_parabolicSchubertVariety_iff.mp hx with ⟨u, hu, hle, hxu⟩
  exact T.mem_parabolicSchubertVariety_iff.mpr ⟨u, hu, hle, T.smul_mem_parabolicSchubertCell hb hxu⟩

/-- Every parabolic Schubert variety $X_w^{P_J}$ contains its top cell $C_w^{P_J}$. -/
theorem parabolicSchubertCell_subset_parabolicSchubertVariety (J : Set T.simple)
    (w : T.WeylGroup) : T.parabolicSchubertCell J w ⊆ T.parabolicSchubertVariety J w := fun _ hx ↦
  T.mem_parabolicSchubertVariety_iff.mpr ⟨T.coxeterSystem.minimalCosetRep J w,
    T.coxeterSystem.isMinimalCosetRep_minimalCosetRep J w, T.coxeterSystem.bruhatLE_refl _,
    (T.parabolicSchubertCell_minimalCosetRep J w).symm ▸ hx⟩

/-- Every parabolic Schubert variety $X_w^{P_J}$ is nonempty. -/
theorem parabolicSchubertVariety_nonempty (J : Set T.simple) (w : T.WeylGroup) :
    (T.parabolicSchubertVariety J w).Nonempty :=
  (T.parabolicSchubertCell_nonempty J w).mono
    (T.parabolicSchubertCell_subset_parabolicSchubertVariety J w)

/-- Passing to the minimal coset representative $\mathrm{proj}_J(w)$ leaves $X_w^{P_J}$
unchanged. -/
@[simp, grind =]
theorem parabolicSchubertVariety_minimalCosetRep (J : Set T.simple) (w : T.WeylGroup) :
    T.parabolicSchubertVariety J (T.coxeterSystem.minimalCosetRep J w) =
      T.parabolicSchubertVariety J w := by
  simp only [parabolicSchubertVariety_def, T.coxeterSystem.minimalCosetRep_minimalCosetRep]

/-- Inclusion $C_u^{P_J} \subseteq X_w^{P_J}$ ($u, w \in W^J$) is equivalent to $u \le w$. -/
theorem parabolicSchubertCell_subset_parabolicSchubertVariety_iff {J : Set T.simple}
    {u w : T.WeylGroup} (hu : T.coxeterSystem.IsMinimalCosetRep J u)
    (hw : T.coxeterSystem.IsMinimalCosetRep J w) :
    T.parabolicSchubertCell J u ⊆ T.parabolicSchubertVariety J w ↔
      T.coxeterSystem.BruhatLE u w := by
  refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨x, hx⟩ := T.parabolicSchubertCell_nonempty J u
    obtain ⟨v, hv, hvw, hxv⟩ := T.mem_parabolicSchubertVariety_iff.mp (h hx)
    rw [hw.minimalCosetRep_eq T.coxeterSystem] at hvw
    exact hu.eq_of_inv_mul_mem T.coxeterSystem hv
      ((T.parabolicSchubertCell_inter_nonempty_iff J u v).mp ⟨x, hx, hxv⟩) ▸ hvw
  · refine T.mem_parabolicSchubertVariety_iff.mpr ⟨u, hu, ?_, hx⟩
    rwa [hw.minimalCosetRep_eq T.coxeterSystem]

/-- Inclusion $X_u^{P_J} \subseteq X_w^{P_J}$ ($u, w \in W^J$) is equivalent to $u \le w$. -/
theorem parabolicSchubertVariety_subset_iff {J : Set T.simple} {u w : T.WeylGroup}
    (hu : T.coxeterSystem.IsMinimalCosetRep J u) (hw : T.coxeterSystem.IsMinimalCosetRep J w) :
    T.parabolicSchubertVariety J u ⊆ T.parabolicSchubertVariety J w ↔
      T.coxeterSystem.BruhatLE u w := by
  refine ⟨fun h ↦ (T.parabolicSchubertCell_subset_parabolicSchubertVariety_iff hu hw).mp
    ((T.parabolicSchubertCell_subset_parabolicSchubertVariety J u).trans h), fun h x hx ↦ ?_⟩
  obtain ⟨v, hv, hvu, hxv⟩ := T.mem_parabolicSchubertVariety_iff.mp hx
  rw [hu.minimalCosetRep_eq T.coxeterSystem] at hvu
  exact T.mem_parabolicSchubertVariety_iff.mpr
    ⟨v, hv, by rw [hw.minimalCosetRep_eq T.coxeterSystem]; exact hvu.trans h, hxv⟩

/-- **Bruhat order embedding** on $W^J$: for $u, w \in W^J$, $X_u^{P_J} \subseteq X_w^{P_J}$,
$C_u^{P_J} \subseteq X_w^{P_J}$, and $u \le w$ are equivalent. -/
theorem parabolicSchubertVariety_tfae {J : Set T.simple} {u w : T.WeylGroup}
    (hu : T.coxeterSystem.IsMinimalCosetRep J u) (hw : T.coxeterSystem.IsMinimalCosetRep J w) :
    List.TFAE [T.parabolicSchubertVariety J u ⊆ T.parabolicSchubertVariety J w,
      T.parabolicSchubertCell J u ⊆ T.parabolicSchubertVariety J w,
      T.coxeterSystem.BruhatLE u w] := by
  tfae_have 1 ↔ 3 := T.parabolicSchubertVariety_subset_iff hu hw
  tfae_have 2 ↔ 3 := T.parabolicSchubertCell_subset_parabolicSchubertVariety_iff hu hw; tfae_finish

/-- Two minimal coset representatives $u, w \in W^J$ define equal Schubert varieties iff $u = w$. -/
theorem parabolicSchubertVariety_eq_iff_of_isMinimalCosetRep {J : Set T.simple}
    {u w : T.WeylGroup} (hu : T.coxeterSystem.IsMinimalCosetRep J u)
    (hw : T.coxeterSystem.IsMinimalCosetRep J w) :
    T.parabolicSchubertVariety J u = T.parabolicSchubertVariety J w ↔ u = w :=
  ⟨fun h ↦ ((T.parabolicSchubertVariety_subset_iff hu hw).mp h.le).antisymm
    ((T.parabolicSchubertVariety_subset_iff hw hu).mp h.ge), fun h ↦ h ▸ rfl⟩

/-- The assignment $u \mapsto X_u^{P_J}$ is injective on minimal coset representatives $W^J$. -/
theorem parabolicSchubertVariety_injective_on_minimalCosetRep (J : Set T.simple) :
    Function.Injective (fun u : {u : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J u} ↦
      T.parabolicSchubertVariety J u.1) :=
  fun u w h ↦ Subtype.ext ((T.parabolicSchubertVariety_eq_iff_of_isMinimalCosetRep u.2 w.2).mp h)

/-- **Demazure's Bott--Samelson closure formula**: for any finite word $\omega = (s_1, \dots, s_m)$
in $S$, $\pi_J(P_{\{s_1\}} \cdots P_{\{s_m\}} P_J) = X_{\delta(\omega)}^{P_J}$. -/
theorem image_mk_rankOneParabolicProd_mul_eq_parabolicSchubertVariety
    (J : Set T.simple) (ω : List T.simple) :
    (QuotientGroup.mk : G → G ⧸ T.standardParabolic J) ''
        (T.rankOneParabolicProd ω * (T.standardParabolic J : Set G)) =
      T.parabolicSchubertVariety J (T.coxeterSystem.demazureProd ω) := by
  rw [T.image_mk_rankOneParabolicProd_mul_standardParabolic J ω]
  ext x; simp only [Set.mem_iUnion, Subtype.exists, mem_parabolicSchubertVariety_iff]
  constructor
  · rintro ⟨u, ⟨hu, v, hv, hcoset⟩, hxu⟩
    have hu_eq : u = T.coxeterSystem.minimalCosetRep J (T.coxeterSystem.wordProd v) :=
      T.coxeterSystem.eq_minimalCosetRep_iff.mpr ⟨hu, by simpa using inv_mem hcoset⟩
    exact ⟨u, hu, hu_eq ▸
      (T.coxeterSystem.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq.mpr
        ⟨v, hv, rfl⟩).minimalCosetRep J, hxu⟩
  · rintro ⟨u, hu, hle, hxu⟩
    obtain ⟨v, hv, hvprod⟩ :=
      T.coxeterSystem.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq.mp
        (hle.trans (T.coxeterSystem.minimalCosetRep_bruhatLE J _))
    exact ⟨u, ⟨hu, v, hv, by rw [hvprod, inv_mul_cancel]; exact one_mem _⟩, hxu⟩

/-- **Demazure's Bott--Samelson closure formula, parabolic operator form**: $\pi_J(P_{\{s_1\}}
\cdots P_{\{s_m\}} P_J) = X_{\delta_J(\omega)}^{P_J}$. -/
theorem image_mk_rankOneParabolicProd_mul_eq_parabolicDemazureProd
    (J : Set T.simple) (ω : List T.simple) :
    (QuotientGroup.mk : G → G ⧸ T.standardParabolic J) ''
        (T.rankOneParabolicProd ω * (T.standardParabolic J : Set G)) =
      T.parabolicSchubertVariety J (T.coxeterSystem.parabolicDemazureProd J ω) := by
  rw [T.image_mk_rankOneParabolicProd_mul_eq_parabolicSchubertVariety,
    T.coxeterSystem.parabolicDemazureProd_eq_minimalCosetRep_demazureProd,
    T.parabolicSchubertVariety_minimalCosetRep]

/-- **Rank-one parabolic action on Schubert varieties**: for $s \in S$ and $u \in W^J$, $P_{\{s\}}
\cdot X_u^{P_J} = X_{s \star_J u}^{P_J}$. -/
theorem standardParabolic_singleton_smul_parabolicSchubertVariety
    (J : Set T.simple) (s : T.simple) {u : T.WeylGroup}
    (hu : T.coxeterSystem.IsMinimalCosetRep J u) :
    (T.standardParabolic {s} : Set G) • T.parabolicSchubertVariety J u =
      T.parabolicSchubertVariety J (T.coxeterSystem.parabolicDemazureStep J s u) := by
  obtain ⟨τ, hτ, hτu⟩ := T.coxeterSystem.exists_isReduced u
  have hdem : T.coxeterSystem.demazureProd τ = u :=
    (T.coxeterSystem.demazureProd_eq_wordProd_of_isReduced hτ).trans hτu.symm
  have hsmul : ∀ A B : Set G,
      A • ((QuotientGroup.mk : G → G ⧸ T.standardParabolic J) '' B) =
        (QuotientGroup.mk : G → G ⧸ T.standardParabolic J) '' (A * B) := fun A B ↦ by
    ext x; simp only [Set.mem_smul, Set.mem_image, Set.mem_mul]
    exact ⟨by rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩; exact ⟨a, ha, QuotientGroup.mk b, ⟨b, hb, rfl⟩, rfl⟩⟩
  rw [← hdem, ← T.image_mk_rankOneParabolicProd_mul_eq_parabolicSchubertVariety J τ, hsmul,
    ← mul_assoc, ← T.rankOneParabolicProd_cons s τ,
    T.image_mk_rankOneParabolicProd_mul_eq_parabolicSchubertVariety J (s :: τ),
    T.coxeterSystem.demazureProd_cons_eq_demazureStep, hdem,
    ← T.parabolicSchubertVariety_minimalCosetRep J, hu.parabolicDemazureStep_eq T.coxeterSystem]

/-! ### Rank-one minimal coset representatives, longest-element opposition, and colors -/

/-- A simple reflection $s \in S$ belongs to $W^J$ if and only if $s \notin J$. -/
theorem isMinimalCosetRep_simple_iff (J : Set T.simple) (s : T.simple) :
    T.coxeterSystem.IsMinimalCosetRep J (s : T.WeylGroup) ↔ s ∉ J := by
  rw [← T.coxeterSystem_simple s]
  refine ⟨fun h hs ↦ T.coxeterSystem.isMinimalCosetRep_iff.mp h s hs ?_, fun hs ↦ ?_⟩
  · rw [T.coxeterSystem.isRightDescent_iff, T.coxeterSystem.simple_mul_simple_self,
      T.coxeterSystem.length_one, T.coxeterSystem.length_simple]
  · refine (T.coxeterSystem.minimalCosetRepCovBy_one_simple ?_).isMinimalCosetRep_right
    rwa [T.coxeterSystem.simple_mem_parabolic_iff]

/-- Canonical bijection $S \setminus J \xrightarrow{\sim} \{u \in W^J : \ell(u) = 1\}$. -/
noncomputable def simpleNotMemEquivLengthOne (J : Set T.simple) : {s : T.simple // s ∉ J} ≃
      {u : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J u ∧
        T.coxeterSystem.length u = 1} :=
  Equiv.ofBijective
    (fun s ↦ ⟨(s.1 : T.WeylGroup), (T.isMinimalCosetRep_simple_iff J s.1).mpr s.2, by
      rw [← T.coxeterSystem_simple s.1]; exact T.coxeterSystem.length_simple s.1⟩)
    ⟨fun s₁ s₂ h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)),
      fun u ↦ by
        obtain ⟨s, hs⟩ := T.coxeterSystem.length_eq_one_iff.mp u.2.2
        rw [T.coxeterSystem_simple] at hs
        exact ⟨⟨s, (T.isMinimalCosetRep_simple_iff J s).mp (hs ▸ u.2.1)⟩, Subtype.ext hs.symm⟩⟩

/-- Forward evaluation of `TauCeti.TitsSystem.simpleNotMemEquivLengthOne` coerces to the simple
reflection `s`. -/
@[simp, grind =] theorem coe_simpleNotMemEquivLengthOne_apply (J : Set T.simple)
    (s : {s : T.simple // s ∉ J}) : (T.simpleNotMemEquivLengthOne J s).1 = s.1 := rfl

/-- Inverse evaluation of `TauCeti.TitsSystem.simpleNotMemEquivLengthOne` recovers the underlying
element `u`. -/
@[simp, grind =] theorem coe_simpleNotMemEquivLengthOne_symm_apply (J : Set T.simple)
    (u : {u : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J u ∧
      T.coxeterSystem.length u = 1}) :
    (((T.simpleNotMemEquivLengthOne J).symm u).1 : T.WeylGroup) = u.1 :=
  congrArg Subtype.val ((T.simpleNotMemEquivLengthOne J).apply_symm_apply u)

/-- Conjugating a simple reflection by a longest element $w_0$ yields a simple reflection. -/
theorem conj_isLongest_mem_simple {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀)
    (s : T.simple) : w₀ * (s : T.WeylGroup) * w₀ ∈ T.simple := by
  have h1 : T.coxeterSystem.length (w₀ * (s : T.WeylGroup) * w₀) = 1 := by
    have := hw₀.length_mul_add_length (w₀ * (s : T.WeylGroup))
    have := hw₀.length_mul_left_add_length (s : T.WeylGroup)
    have : T.coxeterSystem.length (s : T.WeylGroup) = 1 :=
      T.coxeterSystem_simple s ▸ T.coxeterSystem.length_simple s
    omega
  obtain ⟨t, ht⟩ := T.coxeterSystem.length_eq_one_iff.mp h1
  exact (ht.trans (T.coxeterSystem_simple t)) ▸ t.property

/-- Conjugation $x \mapsto w_0 x w_0$ by a longest element $w_0$ is involutive on
`T.WeylGroup`. -/
theorem conj_isLongest_involutive {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀)
    (x : T.WeylGroup) : w₀ * (w₀ * x * w₀) * w₀ = x := by
  rw [show w₀ * (w₀ * x * w₀) * w₀ = (w₀ * w₀) * x * (w₀ * w₀) by group,
    hw₀.mul_self, one_mul, mul_one]

/-- **Opposition involution** $s \mapsto w_0 s w_0$ on $S$ induced by a longest element $w_0$. -/
noncomputable def oppositionEquiv {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀) :
    T.simple ≃ T.simple where
  toFun s := ⟨w₀ * (s : T.WeylGroup) * w₀, T.conj_isLongest_mem_simple hw₀ s⟩
  invFun s := ⟨w₀ * (s : T.WeylGroup) * w₀, T.conj_isLongest_mem_simple hw₀ s⟩
  left_inv s := Subtype.ext (T.conj_isLongest_involutive hw₀ s)
  right_inv s := Subtype.ext (T.conj_isLongest_involutive hw₀ s)

/-- Evaluation of `TauCeti.TitsSystem.oppositionEquiv` on a simple reflection $s$ is
$w_0 s w_0$. -/
@[simp, grind =]
theorem coe_oppositionEquiv_apply {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀)
    (s : T.simple) : (T.oppositionEquiv hw₀ s : T.WeylGroup) = w₀ * (s : T.WeylGroup) * w₀ := rfl

/-- The inverse of `TauCeti.TitsSystem.oppositionEquiv` equals itself. -/
@[simp, grind =]
theorem oppositionEquiv_symm {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀) :
    (T.oppositionEquiv hw₀).symm = T.oppositionEquiv hw₀ := rfl

/-- The opposition equivalence $s \mapsto w_0 s w_0$ on $S$ is an involution. -/
theorem oppositionEquiv_involutive {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀) :
    Function.Involutive (T.oppositionEquiv hw₀) := (T.oppositionEquiv hw₀).left_inv

/-- Applying `TauCeti.TitsSystem.oppositionEquiv` twice recovers the original simple
reflection. -/
@[simp, grind =] theorem oppositionEquiv_apply_oppositionEquiv {w₀ : T.WeylGroup}
    (hw₀ : T.coxeterSystem.IsLongest w₀) (s : T.simple) :
    T.oppositionEquiv hw₀ (T.oppositionEquiv hw₀ s) = s := T.oppositionEquiv_involutive hw₀ s

private theorem conj_mem_parabolic_oppositionEquiv
    {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀) (J : Set T.simple)
    (p : T.WeylGroup) :
    w₀ * p * w₀ ∈ T.coxeterSystem.parabolic J ↔
      p ∈ T.coxeterSystem.parabolic (T.oppositionEquiv hw₀ ⁻¹' J) := by
  let φ : T.WeylGroup →* T.WeylGroup :=
    { toFun x := w₀ * x * w₀
      map_one' := by rw [mul_one, hw₀.mul_self]
      map_mul' x y := by
        rw [mul_assoc (w₀ * x) w₀ (w₀ * y * w₀), ← mul_assoc w₀ (w₀ * y) w₀,
          hw₀.mul_mul_cancel_left]; group }
  have hle (K : Set T.simple) : T.coxeterSystem.parabolic (T.oppositionEquiv hw₀ ⁻¹' K) ≤
      (T.coxeterSystem.parabolic K).comap φ := T.coxeterSystem.parabolic_le_iff.mpr fun r hr ↦ by
    rw [Subgroup.mem_comap, T.coxeterSystem_simple]
    change w₀ * (r : T.WeylGroup) * w₀ ∈ T.coxeterSystem.parabolic K
    rw [← T.coe_oppositionEquiv_apply hw₀ r, ← T.coxeterSystem_simple]
    exact T.coxeterSystem.simple_mem_parabolic hr
  refine ⟨fun hp ↦ ?_, fun hp ↦ hle J hp⟩
  have hpre : T.oppositionEquiv hw₀ ⁻¹' (T.oppositionEquiv hw₀ ⁻¹' J) = J := by ext s; simp
  have hp' := hle (T.oppositionEquiv hw₀ ⁻¹' J) (hpre.symm ▸ hp)
  rw [Subgroup.mem_comap] at hp'
  exact T.conj_isLongest_involutive hw₀ p ▸ hp'

/-- Every minimal coset representative $u \in W^J$ lies below $w_0^J = \mathrm{proj}_J(w_0)$. -/
theorem bruhatLE_parabolicLongest {J : Set T.simple} {w₀ u : T.WeylGroup}
    (hw₀ : T.coxeterSystem.IsLongest w₀) (hu : T.coxeterSystem.IsMinimalCosetRep J u) :
    T.coxeterSystem.BruhatLE u (T.parabolicLongest J w₀) := by
  simpa only [parabolicLongest_def, hu.minimalCosetRep_eq T.coxeterSystem] using
    (hw₀.bruhatLE u).minimalCosetRep J

/-- When $w_0$ is a longest element of $W$, $X_{w_0^J}^{P_J} = G / P_J$. -/
@[simp, grind =] theorem parabolicSchubertVariety_parabolicLongest {w₀ : T.WeylGroup}
    (hw₀ : T.coxeterSystem.IsLongest w₀) (J : Set T.simple) :
    T.parabolicSchubertVariety J (T.parabolicLongest J w₀) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨⟨u, hu⟩, hxu⟩ := Set.mem_iUnion.mp
    (T.iUnion_parabolicSchubertCell_eq_univ J ▸ Set.mem_univ x)
  exact T.mem_parabolicSchubertVariety_iff.mpr ⟨u, hu, by
    rw [(T.isMinimalCosetRep_parabolicLongest J w₀).minimalCosetRep_eq T.coxeterSystem]
    exact T.bruhatLE_parabolicLongest hw₀ hu, hxu⟩

private theorem colorRep_eq_minimalCosetRep_oppositionEquiv_mul
    {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀) (J : Set T.simple)
    (s : T.simple) :
    T.colorRep J w₀ s =
      T.coxeterSystem.minimalCosetRep J ((T.oppositionEquiv hw₀ s : T.WeylGroup) * w₀) := by
  rw [colorRep_def, coe_oppositionEquiv_apply, mul_assoc, hw₀.mul_self, mul_one]

/-- For every $s \in S \setminus J$, $c_s^J = \mathrm{proj}_J(w_0 s)$ is covered by $w_0^J$ in
$W^J$. -/
theorem minimalCosetRepCovBy_colorRep_parabolicLongest
    {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀) {J : Set T.simple}
    {s : T.simple} (hs : s ∉ J) :
    T.coxeterSystem.MinimalCosetRepCovBy J
      (T.colorRep J w₀ s) (T.parabolicLongest J w₀) := by
  have ht : T.oppositionEquiv hw₀ s ∉ T.oppositionEquiv hw₀ ⁻¹' J := by simpa using hs
  have hrev := hw₀.minimalCosetRepCovBy_minimalCosetRep_mul
    (conj_mem_parabolic_oppositionEquiv T hw₀ J) (T.coxeterSystem.minimalCosetRepCovBy_one_simple
      (by rwa [T.coxeterSystem.simple_mem_parabolic_iff]))
  rw [T.coxeterSystem_simple, one_mul] at hrev
  rwa [colorRep_eq_minimalCosetRep_oppositionEquiv_mul T hw₀ J s, parabolicLongest_def]

/-- For every $s \in S \setminus J$, $\ell(c_s^J) + 1 = \ell(w_0^J)$. -/
theorem length_colorRep_add_one {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀)
    {J : Set T.simple} {s : T.simple} (hs : s ∉ J) :
    T.coxeterSystem.length (T.colorRep J w₀ s) + 1 =
      T.coxeterSystem.length (T.parabolicLongest J w₀) := by
  have hcov := T.minimalCosetRepCovBy_colorRep_parabolicLongest hw₀ hs
  set u₀ := T.parabolicLongest J w₀
  set c := T.colorRep J w₀ s
  have hlt : T.coxeterSystem.length c < T.coxeterSystem.length u₀ :=
    hcov.bruhatLE.length_lt_of_ne hcov.ne
  have hu₀ : T.coxeterSystem.IsMinimalCosetRep J u₀ := T.isMinimalCosetRep_parabolicLongest J w₀
  have hv₀ : u₀⁻¹ * w₀ ∈ T.coxeterSystem.parabolic J := by
    simpa [u₀, parabolicLongest_def] using
      inv_mem (T.coxeterSystem.inv_mul_minimalCosetRep_mem J w₀)
  have hlen₀ : T.coxeterSystem.length w₀ =
      T.coxeterSystem.length u₀ + T.coxeterSystem.length (u₀⁻¹ * w₀) := by
    simpa [mul_inv_cancel_left] using T.coxeterSystem.length_mul_of_isMinimalCosetRep hu₀ hv₀
  have hc : T.coxeterSystem.IsMinimalCosetRep J c := T.isMinimalCosetRep_colorRep J w₀ s
  let v₁ := c⁻¹ * (w₀ * (s : T.WeylGroup))
  have hv₁ : v₁ ∈ T.coxeterSystem.parabolic J := by
    simpa [c, v₁, colorRep_def] using
      inv_mem (T.coxeterSystem.inv_mul_minimalCosetRep_mem J (w₀ * (s : T.WeylGroup)))
  have hlen₁ : T.coxeterSystem.length (w₀ * (s : T.WeylGroup)) =
      T.coxeterSystem.length c + T.coxeterSystem.length v₁ := by
    simpa [v₁] using T.coxeterSystem.length_mul_of_isMinimalCosetRep hc hv₁
  have hu₀v₁ : T.coxeterSystem.length (u₀ * v₁) =
      T.coxeterSystem.length u₀ + T.coxeterSystem.length v₁ :=
    T.coxeterSystem.length_mul_of_isMinimalCosetRep hu₀ hv₁
  have hmax := hw₀.length_le (u₀ * v₁)
  have hlen_ws := hw₀.length_mul_left_add_length (s : T.WeylGroup)
  have hs1 : T.coxeterSystem.length (s : T.WeylGroup) = 1 :=
    T.coxeterSystem_simple s ▸ T.coxeterSystem.length_simple s
  omega

/-- The assignment $s \mapsto c_s^J$ on $S \setminus J$ is injective. -/
theorem colorRep_injective {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀)
    (J : Set T.simple) :
    Function.Injective (fun s : {s : T.simple // s ∉ J} ↦ T.colorRep J w₀ s.1) := by
  let J' := T.oppositionEquiv hw₀ ⁻¹' J
  have hJ'J := conj_mem_parabolic_oppositionEquiv T hw₀ J
  intro s₁ s₂ h; dsimp only at h
  have hmin : ∀ s : {s : T.simple // s ∉ J},
      T.coxeterSystem.IsMinimalCosetRep J' (T.oppositionEquiv hw₀ s.1 : T.WeylGroup) := fun s ↦ by
    rw [T.isMinimalCosetRep_simple_iff]
    simpa only [J', Set.mem_preimage, T.oppositionEquiv_apply_oppositionEquiv] using s.2
  rw [colorRep_eq_minimalCosetRep_oppositionEquiv_mul T hw₀ J s₁.1,
    colorRep_eq_minimalCosetRep_oppositionEquiv_mul T hw₀ J s₂.1] at h
  have heq : (T.oppositionEquiv hw₀ s₁.1 : T.WeylGroup) =
      (T.oppositionEquiv hw₀ s₂.1 : T.WeylGroup) := by
    rw [← hw₀.minimalCosetRep_mul_minimalCosetRep_mul hJ'J (hmin s₁), h,
      hw₀.minimalCosetRep_mul_minimalCosetRep_mul hJ'J (hmin s₂)]
  exact Subtype.ext ((T.oppositionEquiv hw₀).injective (Subtype.ext heq))

/-- The assignment $s \mapsto D_s^J = X_{c_s^J}^{P_J}$ on $S \setminus J$ is injective. -/
theorem schubertColor_injective {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀)
    (J : Set T.simple) :
    Function.Injective (fun s : {s : T.simple // s ∉ J} ↦ T.schubertColor J w₀ s.1) :=
  fun s₁ s₂ h ↦ T.colorRep_injective hw₀ J
    ((T.parabolicSchubertVariety_eq_iff_of_isMinimalCosetRep
      (T.isMinimalCosetRep_colorRep J w₀ s₁.1) (T.isMinimalCosetRep_colorRep J w₀ s₂.1)).mp h)

private theorem exists_le_colorRep_of_ne_parabolicLongest
    {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀) {J : Set T.simple}
    {u : T.WeylGroup} (hu : T.coxeterSystem.IsMinimalCosetRep J u)
    (hne : u ≠ T.parabolicLongest J w₀) :
    ∃ s : {s : T.simple // s ∉ J}, T.coxeterSystem.BruhatLE u (T.colorRep J w₀ s.1) := by
  let J' := T.oppositionEquiv hw₀ ⁻¹' J
  have hJ'J := conj_mem_parabolic_oppositionEquiv T hw₀ J
  have hJJ' := hw₀.conj_mem_parabolic_iff_symm hJ'J
  set u' := T.coxeterSystem.minimalCosetRep J' (u * w₀)
  have hu' : T.coxeterSystem.IsMinimalCosetRep J' u' :=
    T.coxeterSystem.isMinimalCosetRep_minimalCosetRep J' (u * w₀)
  have hu'_ne : u' ≠ 1 := fun h1 ↦ hne <| by
    have hrev := hw₀.minimalCosetRep_mul_minimalCosetRep_mul hJJ' hu
    change T.coxeterSystem.minimalCosetRep J (u' * w₀) = u at hrev
    rw [← hrev, h1, one_mul, parabolicLongest_def]
  obtain ⟨ω, hωred, hωu'⟩ := T.coxeterSystem.exists_isReduced u'
  obtain rfl | ⟨ω₀, r, rfl⟩ := List.eq_nil_or_concat' ω
  · exact absurd (hωu'.trans T.coxeterSystem.wordProd_nil) hu'_ne
  have hr_desc : T.coxeterSystem.IsRightDescent u' r := by
    rw [CoxeterSystem.IsRightDescent, hωu', hωred.eq, T.coxeterSystem.wordProd_append,
      T.coxeterSystem.wordProd_singleton, T.coxeterSystem.simple_mul_simple_cancel_right,
      List.length_append, List.length_singleton]
    exact Nat.lt_succ_of_le (T.coxeterSystem.length_wordProd_le ω₀)
  have hr_notMem : r ∉ J' := fun hrJ' ↦
    T.coxeterSystem.isMinimalCosetRep_iff.mp hu' r hrJ' hr_desc
  refine ⟨⟨T.oppositionEquiv hw₀ r, hr_notMem⟩, ?_⟩
  rw [colorRep_eq_minimalCosetRep_oppositionEquiv_mul T hw₀ J,
    T.oppositionEquiv_apply_oppositionEquiv]
  have hr_le_u' : T.coxeterSystem.BruhatLE (r : T.WeylGroup) u' := by
    rw [hωu', ← T.coxeterSystem_simple r, ← T.coxeterSystem.wordProd_singleton r]
    exact T.coxeterSystem.bruhatLE_wordProd_of_sublist hωred (List.sublist_append_right ω₀ [r])
  have hrev := (hw₀.bruhatLE_minimalCosetRep_mul_iff hJ'J
    ((T.isMinimalCosetRep_simple_iff J' r).mpr hr_notMem) hu').mpr hr_le_u'
  rwa [hw₀.minimalCosetRep_mul_minimalCosetRep_mul hJJ' hu] at hrev

/-- **Open Borel cell boundary**: $(C_{w_0^J}^{P_J})^c = \bigcup_{s \in S \setminus J} D_s^J$. -/
theorem compl_parabolicSchubertCell_parabolicLongest {w₀ : T.WeylGroup}
    (hw₀ : T.coxeterSystem.IsLongest w₀) (J : Set T.simple) :
    (T.parabolicSchubertCell J (T.parabolicLongest J w₀))ᶜ =
      ⋃ s : {s : T.simple // s ∉ J}, T.schubertColor J w₀ s.1 := by
  ext x; simp only [Set.mem_compl_iff, Set.mem_iUnion, schubertColor_def]
  constructor
  · intro hx_not
    obtain ⟨⟨u, hu⟩, hxu⟩ := Set.mem_iUnion.mp
      (T.iUnion_parabolicSchubertCell_eq_univ J ▸ Set.mem_univ x)
    obtain ⟨s, hle⟩ := exists_le_colorRep_of_ne_parabolicLongest T hw₀ hu
      (fun heq ↦ hx_not (heq ▸ hxu))
    refine ⟨s, T.mem_parabolicSchubertVariety_iff.mpr ⟨u, hu, ?_, hxu⟩⟩
    rwa [(T.isMinimalCosetRep_colorRep J w₀ s.1).minimalCosetRep_eq T.coxeterSystem]
  · rintro ⟨s, hx_col⟩ hx_top
    obtain ⟨u, hu, hle, hxu⟩ := T.mem_parabolicSchubertVariety_iff.mp hx_col
    rw [(T.isMinimalCosetRep_colorRep J w₀ s.1).minimalCosetRep_eq T.coxeterSystem] at hle
    have hu_eq := hu.eq_of_inv_mul_mem T.coxeterSystem (T.isMinimalCosetRep_parabolicLongest J w₀)
      ((T.parabolicSchubertCell_inter_nonempty_iff J u (T.parabolicLongest J w₀)).mp
        ⟨x, hxu, hx_top⟩)
    subst hu_eq
    have hcov := T.minimalCosetRepCovBy_colorRep_parabolicLongest hw₀ s.2
    exact hcov.ne (hcov.bruhatLE.antisymm hle)

/-- Set-difference form: $(G / P_J) \setminus C_{w_0^J}^{P_J} = \bigcup_{s \in S \setminus J}
D_s^J$. -/
theorem univ_diff_parabolicSchubertCell_parabolicLongest {w₀ : T.WeylGroup}
    (hw₀ : T.coxeterSystem.IsLongest w₀) (J : Set T.simple) :
    Set.univ \ T.parabolicSchubertCell J (T.parabolicLongest J w₀) =
      ⋃ s : {s : T.simple // s ∉ J}, T.schubertColor J w₀ s.1 := by
  rw [← Set.compl_eq_univ_sdiff, T.compl_parabolicSchubertCell_parabolicLongest hw₀ J]

private theorem parabolicDemazureStep_colorRep_eq_parabolicLongest_iff
    {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀) {J : Set T.simple}
    {s : T.simple} (hs : s ∉ J) (t : T.simple) :
    T.coxeterSystem.parabolicDemazureStep J t (T.colorRep J w₀ s) =
      T.parabolicLongest J w₀ ↔
        (t : T.WeylGroup) = w₀ * (s : T.WeylGroup) * w₀ := by
  let J' := T.oppositionEquiv hw₀ ⁻¹' J
  have hJ'J := conj_mem_parabolic_oppositionEquiv T hw₀ J
  let t_s := T.oppositionEquiv hw₀ s
  have ht_s_notMem : t_s ∉ J' := by
    simpa only [J', t_s, Set.mem_preimage, T.oppositionEquiv_apply_oppositionEquiv] using hs
  constructor
  · intro heq
    have hne : T.coxeterSystem.parabolicDemazureStep J t (T.colorRep J w₀ s) ≠
        T.colorRep J w₀ s := heq ▸ (T.minimalCosetRepCovBy_colorRep_parabolicLongest hw₀ hs).ne.symm
    have hc := T.isMinimalCosetRep_colorRep J w₀ s
    by_cases hdesc : T.coxeterSystem.IsLeftDescent (T.colorRep J w₀ s) t
    · exact absurd ((hc.parabolicDemazureStep_of_isLeftDescent T.coxeterSystem hdesc).2) hne
    by_cases hmin : T.coxeterSystem.IsMinimalCosetRep J
        (T.coxeterSystem.simple t * T.colorRep J w₀ s)
    · rw [(hc.parabolicDemazureStep_of_not_isLeftDescent_of_min
        T.coxeterSystem hdesc hmin).1, T.coxeterSystem_simple] at heq
      have htw₀ : T.colorRep J w₀ s =
          T.coxeterSystem.minimalCosetRep J ((t : T.WeylGroup) * w₀) :=
        T.coxeterSystem.eq_minimalCosetRep_iff.mpr ⟨hc, by
          rw [← T.simple_mul_simple_cancel_left t.property (T.colorRep J w₀ s), heq,
            parabolicLongest_def]
          simpa [mul_assoc] using T.coxeterSystem.inv_mul_minimalCosetRep_mem J w₀⟩
      rw [colorRep_eq_minimalCosetRep_oppositionEquiv_mul T hw₀ J s] at htw₀
      have hcoset := T.coxeterSystem.minimalCosetRep_eq_minimalCosetRep_iff.mp htw₀
      have hmemJ' : (t_s : T.WeylGroup)⁻¹ * (t : T.WeylGroup) ∈ T.coxeterSystem.parabolic J' :=
        (hJ'J _).mp (by
          rwa [show w₀ * ((t_s : T.WeylGroup)⁻¹ * (t : T.WeylGroup)) * w₀ =
            ((t_s : T.WeylGroup) * w₀)⁻¹ * ((t : T.WeylGroup) * w₀) by
              rw [mul_inv_rev, hw₀.inv_eq]; group])
      by_cases htJ' : t ∈ J'
      · have ht_mem : (t : T.WeylGroup) ∈ T.coxeterSystem.parabolic J' :=
          T.coxeterSystem_simple t ▸ T.coxeterSystem.simple_mem_parabolic htJ'
        have hts_mem : (t_s : T.WeylGroup) ∈ T.coxeterSystem.parabolic J' := by
          simpa [mul_assoc] using mul_mem ht_mem (inv_mem hmemJ')
        rw [← T.coxeterSystem_simple t_s, T.coxeterSystem.simple_mem_parabolic_iff] at hts_mem
        exact absurd hts_mem ht_s_notMem
      · exact (((T.isMinimalCosetRep_simple_iff J' t_s).mpr ht_s_notMem).eq_of_inv_mul_mem
          T.coxeterSystem ((T.isMinimalCosetRep_simple_iff J' t).mpr htJ') hmemJ').symm
    · exact absurd ((hc.parabolicDemazureStep_of_not_isLeftDescent_of_not_min
        T.coxeterSystem hdesc hmin).2) hne
  · intro ht_eq
    have htt : t = t_s := Subtype.ext ht_eq
    rw [htt, colorRep_eq_minimalCosetRep_oppositionEquiv_mul T hw₀ J s,
      ← T.coxeterSystem.minimalCosetRep_demazureStep]
    have hnot : ¬ T.coxeterSystem.IsLeftDescent ((t_s : T.WeylGroup) * w₀) t_s := by
      rw [T.coxeterSystem.not_isLeftDescent_iff, T.coxeterSystem_simple,
        T.simple_mul_simple_cancel_left t_s.property]
      have := hw₀.length_mul_add_length (t_s : T.WeylGroup)
      have : T.coxeterSystem.length (t_s : T.WeylGroup) = 1 :=
        T.coxeterSystem_simple t_s ▸ T.coxeterSystem.length_simple t_s
      omega
    rw [T.coxeterSystem.demazureStep_of_not_isLeftDescent hnot, T.coxeterSystem_simple,
      T.simple_mul_simple_cancel_left t_s.property, parabolicLongest_def]

/-- **Rank-one parabolic color criterion**: for $s \in S \setminus J$ and $t \in S$, $P_{\{t\}}
\cdot D_s^J = G / P_J$ holds if and only if $t = w_0 s w_0$. -/
theorem standardParabolic_singleton_smul_schubertColor_eq_univ_iff
    {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀) {J : Set T.simple}
    {s : T.simple} (hs : s ∉ J) (t : T.simple) :
    (T.standardParabolic {t} : Set G) • T.schubertColor J w₀ s = Set.univ ↔
      (t : T.WeylGroup) = w₀ * (s : T.WeylGroup) * w₀ := by
  rw [schubertColor_def, T.standardParabolic_singleton_smul_parabolicSchubertVariety J t
    (T.isMinimalCosetRep_colorRep J w₀ s), ← T.parabolicSchubertVariety_parabolicLongest hw₀ J,
    T.parabolicSchubertVariety_eq_iff_of_isMinimalCosetRep
      (T.coxeterSystem.isMinimalCosetRep_parabolicDemazureStep J t _)
      (T.isMinimalCosetRep_parabolicLongest J w₀),
    parabolicDemazureStep_colorRep_eq_parabolicLongest_iff T hw₀ hs t]

/-- **Rank-one parabolic color invariance**: for $s \in S \setminus J$ and $t \in S$ with $t \ne
w_0 s w_0$, $P_{\{t\}} \cdot D_s^J = D_s^J$. -/
theorem standardParabolic_singleton_smul_schubertColor_of_ne
    {w₀ : T.WeylGroup} (hw₀ : T.coxeterSystem.IsLongest w₀) {J : Set T.simple}
    {s : T.simple} (hs : s ∉ J) {t : T.simple}
    (ht : (t : T.WeylGroup) ≠ w₀ * (s : T.WeylGroup) * w₀) :
    (T.standardParabolic {t} : Set G) • T.schubertColor J w₀ s = T.schubertColor J w₀ s := by
  rw [schubertColor_def, T.standardParabolic_singleton_smul_parabolicSchubertVariety J t
    (T.isMinimalCosetRep_colorRep J w₀ s)]
  have hstep_min := T.coxeterSystem.isMinimalCosetRep_parabolicDemazureStep J t (T.colorRep J w₀ s)
  rcases (T.minimalCosetRepCovBy_colorRep_parabolicLongest hw₀ hs).eq_or_eq _ hstep_min
      ((T.isMinimalCosetRep_colorRep J w₀ s).bruhatLE_parabolicDemazureStep T.coxeterSystem t)
      (T.bruhatLE_parabolicLongest hw₀ hstep_min) with heq | heq
  · rw [heq]
  · exact absurd ((parabolicDemazureStep_colorRep_eq_parabolicLongest_iff T hw₀ hs t).mp heq) ht

end TauCeti.TitsSystem

/-! ### Concrete `[Nontrivial]` witness on $\mathrm{GL}_2(\mathbb{Q})$ -/

namespace TauCeti
section Witnesses

/-- Explicit witness that $\mathbb{Q}^\times$ has at least two distinct units ($1 \ne -1$). -/
theorem nontrivial_rat_units : Nontrivial ℚˣ :=
  ⟨⟨1, -1, fun h ↦ by have := congrArg Units.val h; norm_num at this⟩⟩

/-- The unique simple reflection $s_0$ of `TauCeti.glTitsSystem ℚ 1`. -/
noncomputable def gl2RatSimple : let _ : Nontrivial ℚˣ := nontrivial_rat_units
    (glTitsSystem ℚ 1).simple :=
  let _ : Nontrivial ℚˣ := nontrivial_rat_units
  ⟨QuotientGroup.mk (glTitsSystemSimpleRep ℚ 1 0), by rw [glTitsSystem_simple]; exact ⟨0, rfl⟩⟩

private theorem coe_gl2RatSimple : let _ : Nontrivial ℚˣ := nontrivial_rat_units
    (gl2RatSimple : (glTitsSystem ℚ 1).WeylGroup) =
      QuotientGroup.mk (glTitsSystemSimpleRep ℚ 1 0) := rfl

/-- `TauCeti.gl2RatSimple` is the longest element of `TauCeti.glTitsSystem ℚ 1`. -/
theorem isLongest_gl2RatSimple : let _ : Nontrivial ℚˣ := nontrivial_rat_units
    (glTitsSystem ℚ 1).coxeterSystem.IsLongest (gl2RatSimple : (glTitsSystem ℚ 1).WeylGroup) := by
  let _ : Nontrivial ℚˣ := nontrivial_rat_units
  rw [CoxeterSystem.isLongest_iff]; intro u
  let e := glTitsSystemWeylGroupMulEquivPerm ℚ 1
  have hperm : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
  have hu : u = 1 ∨ u = (gl2RatSimple : (glTitsSystem ℚ 1).WeylGroup) := by
    rcases hperm (e u) with h1 | hswap
    · exact Or.inl (e.injective (h1.trans (map_one e).symm))
    · refine Or.inr (e.injective ?_)
      rw [hswap, coe_gl2RatSimple]; exact (glTitsSystemWeylGroupMulEquivPerm_simpleRep ℚ 1 0).symm
  rcases hu with rfl | rfl
  · rw [one_mul, (glTitsSystem ℚ 1).coxeterSystem.length_one, add_zero]
  · rw [(glTitsSystem ℚ 1).simple_mul_simple_self gl2RatSimple.property,
      (glTitsSystem ℚ 1).coxeterSystem.length_one, zero_add]

/-- Concrete `[Nontrivial]` witness on $\mathrm{GL}_2(\mathbb{Q}) / P_\emptyset$ for the Schubert
color $D_{s_0}^\emptyset \ne \mathrm{GL}_2(\mathbb{Q}) / P_\emptyset$, open-cell boundary, and
$P_{\{s_0\}}$-sweep. -/
theorem nontrivial_and_schubertColor_gl2Rat : let _ : Nontrivial ℚˣ := nontrivial_rat_units
    let T := glTitsSystem ℚ 1; let s₀ := gl2RatSimple
    Nontrivial (Matrix.GeneralLinearGroup (Fin 2) ℚ ⧸ T.standardParabolic ∅) ∧
      (T.parabolicSchubertCell ∅ (T.parabolicLongest ∅ (s₀ : T.WeylGroup)))ᶜ =
        T.schubertColor ∅ (s₀ : T.WeylGroup) s₀ ∧
      (T.standardParabolic {s₀} : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) •
        T.schubertColor ∅ (s₀ : T.WeylGroup) s₀ = Set.univ ∧
      T.schubertColor ∅ (s₀ : T.WeylGroup) s₀ ≠ Set.univ := by
  let _ : Nontrivial ℚˣ := nontrivial_rat_units
  let T := glTitsSystem ℚ 1; let s₀ := gl2RatSimple
  refine ⟨?_, ?_, ?_, fun huniv ↦ ?_⟩
  · obtain ⟨x₁, hx₁⟩ := T.parabolicSchubertCell_nonempty ∅ 1
    obtain ⟨x₂, hx₂⟩ := T.parabolicSchubertCell_nonempty ∅ (s₀ : T.WeylGroup)
    refine ⟨⟨x₁, x₂, fun h ↦ T.simple_ne_one s₀.property ?_⟩⟩
    have hc := (T.parabolicSchubertCell_inter_nonempty_iff ∅ 1 _).mp ⟨x₁, hx₁, h ▸ hx₂⟩
    rwa [inv_one, one_mul, T.coxeterSystem.parabolic_empty, Subgroup.mem_bot] at hc
  · rw [T.compl_parabolicSchubertCell_parabolicLongest isLongest_gl2RatSimple ∅]
    refine Set.Subset.antisymm (Set.iUnion_subset fun ⟨s, _⟩ ↦ ?_)
      (Set.subset_iUnion (fun u : {s : T.simple // s ∉ (∅ : Set T.simple)} ↦
        T.schubertColor ∅ (s₀ : T.WeylGroup) u.1) ⟨s₀, Set.notMem_empty _⟩)
    obtain ⟨i, hi⟩ := (Set.ext_iff.mp (glTitsSystem_simple ℚ 1) (s : T.WeylGroup)).mp s.property
    have hi0 : i = 0 := Subsingleton.elim i 0
    have hs_eq : s = gl2RatSimple := Subtype.ext ((hi0 ▸ hi).symm.trans coe_gl2RatSimple.symm)
    rw [hs_eq]
  · rw [T.standardParabolic_singleton_smul_schubertColor_eq_univ_iff isLongest_gl2RatSimple
      (Set.notMem_empty s₀) s₀, mul_assoc, T.simple_mul_simple_self s₀.property, mul_one]
  · rw [← T.parabolicSchubertVariety_parabolicLongest isLongest_gl2RatSimple ∅] at huniv
    exact (T.minimalCosetRepCovBy_colorRep_parabolicLongest isLongest_gl2RatSimple
      (Set.notMem_empty s₀)).ne ((T.parabolicSchubertVariety_eq_iff_of_isMinimalCosetRep
        (T.isMinimalCosetRep_colorRep ∅ _ s₀) (T.isMinimalCosetRep_parabolicLongest ∅ _)).mp huniv)

end Witnesses
end TauCeti
