module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.Topology.Homotopy.SerreFibration.Basic

import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Singular.Fibration.CellFiber
import TauCeti.AlgebraicTopology.Singular.Fibration.FiberInclusion
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Topology.Homotopy.MappingPath.Exact

/-!
# Two-Column Degeneration, the Wang Sequence, and Loop-Sphere Homology

This module develops two-column spectral sequence degeneration, the topological Wang long exact
sequence for Serre fibrations over spheres, and the singular homology and cohomology modules of
based loop spaces $\Omega S^{n+1}$:

1. **Algebraic two-column degeneration and Wang sequence**: two-column homological $E^2$ spectral
   sequences concentrated in columns $0$ and $d \ge 2$ degenerate outside page $d$ and splice
   across abutment short exact sequences into the algebraic Wang long exact sequence.
2. **Topological Wang long exact sequence**: for Serre fibrations $p : E \longrightarrow S^d$
   ($d \ge 2$), the pair $(E, p^{-1}(x_0))$ vanishes in relative homology below degree $d$ and
   satisfies $H_{m+d}(E, p^{-1}(x_0); R) \cong H_m(p^{-1}(x_0); R)$, yielding low-degree
   fiber-inclusion isomorphisms and the exact Wang sequence in every degree.
3. **Loop-sphere homology and cohomology modules**: specializing to the contractible path-loop
   fibration of `TopCat.sphere (n + 1)` ($n \ge 1$) gives $H_m(\Omega S^{n+1}; R) \cong
   H_{m+n}(\Omega S^{n+1}; R)$ and closed-form homology and universal-coefficient cohomology.

## Main declarations

- **Algebraic Wang sequence**: `CategoryTheory.SpectralSequence.twoColumn_page_d_eq_zero`,
  `twoColumnPageXIsoPageTwo`, `twoColumnPageXIsoPageSucc`, `twoColumnTransgression`,
  `twoColumnFourTermIn`, `twoColumnFourTermOut`, `twoColumn_exact_in_d`, `twoColumn_exact_d_out`,
  `twoColumnWangProj`, `twoColumnWangIncl`, `twoColumnWang_exact_abutment_left`,
  `twoColumnWang_exact_colD`, `twoColumnWang_exact_colZero`, `twoColumnWang_exact_abutment_right`.
- **Topological Wang sequence**: `TauCeti.TopCat.fiberSingularHomologyIsoOfPath`,
  `subsingleton_homotopyGroup_topCatSphere`,
  `isZero_singularHomology_preimage_sphere_singleton`, `preimageSphereSingletonSingularHomologyIso`,
  `isIso_singularHomologyMap_sphere_fiberι`, `epi_singularHomologyMap_sphere_fiberι`,
  `wangProj`, `wangDerivation`, `wang_exact_total`, `wang_exact_proj_derivation`,
  `wang_exact_derivation_fiberι`.
- **Loop spheres**: `TauCeti.TopCat.pathConnectedSpace_loopSpace_topCatSphere`,
  `loopSphereSingularHomologyPeriodIso`, `loopSphereSingularHomologyIsoOfDvd`,
  `isZero_loopSphereSingularHomology_of_not_dvd`, `loopSphereSingularCohomologyEquivOfDvd`,
  `isZero_loopSphereSingularCohomology_of_not_dvd`,
  `nontrivial_loopSphere_three_singularHomology_int`,
  `nontrivial_loopSphere_two_singularCohomology_int`.
-/

public section
noncomputable section

/-! ## Algebraic Two-Column Degeneration and Wang Sequence -/

namespace CategoryTheory.SpectralSequence

open Category Limits

section TwoColumn

variable {C : Type*} [Category* C] [Abelian C]

private lemma rel_homologicalUp_iff (r : ℤ) (pq pq' : ℤ × ℤ) :
    (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).Rel pq pq' ↔
      pq.1 - r = pq'.1 ∧ pq.2 + (r - 1) = pq'.2 := by
  rw [ComplexShape.up'_Rel, Prod.mk_add_mk, Prod.mk.injEq]; omega

private def pageXIsoOfPageDEqZero {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence C c r₀) {r r' : ℤ} (hr₀ : r₀ ≤ r) (hrr' : r ≤ r')
    (hd : ∀ s (hs : r ≤ s), s < r' → ∀ pq pq', (E.page s (hr₀.trans hs)).d pq pq' = 0) (pq : κ) :
    (E.page r' (hr₀.trans hrr')).X pq ≅ (E.page r hr₀).X pq :=
  Int.leInduction
    (motive := fun s hrs ↦ ∀ (_ : s ≤ r'), (E.page s (hr₀.trans hrs)).X pq ≅ (E.page r hr₀).X pq)
    (fun _ ↦ Iso.refl _)
    (fun s hrs ih _ ↦ (E.iso s (s + 1) pq rfl (hr₀.trans hrs)).symm ≪≫
      ((E.page s (hr₀.trans hrs)).isoHomologyπ _ pq rfl (hd s hrs (by omega) _ _)).symm ≪≫
      (E.page s (hr₀.trans hrs)).iCyclesIso pq _ rfl (hd s hrs (by omega) _ _) ≪≫ ih (by omega))
    r' hrr' le_rfl

private lemma exact_comp_mono {X₁ X₂ X₃ Y : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {hfg : f ≫ g = 0}
    (h : (ShortComplex.mk f g hfg).Exact) (u : X₃ ⟶ Y) [Mono u] (hfu : f ≫ (g ≫ u) = 0) :
    (ShortComplex.mk f (g ≫ u) hfu).Exact :=
  let φ : ShortComplex.mk f g hfg ⟶ ShortComplex.mk f (g ≫ u) hfu :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := u, comm₁₂ := by simp, comm₂₃ := by simp }
  have : Mono φ.τ₃ := inferInstanceAs (Mono u)
  (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 h

private lemma exact_epi_comp {W X₁ X₂ X₃ : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {hfg : f ≫ g = 0}
    (h : (ShortComplex.mk f g hfg).Exact) (v : W ⟶ X₁) [Epi v] (hvf : (v ≫ f) ≫ g = 0) :
    (ShortComplex.mk (v ≫ f) g hvf).Exact :=
  let φ : ShortComplex.mk (v ≫ f) g hvf ⟶ ShortComplex.mk f g hfg :=
    { τ₁ := v, τ₂ := 𝟙 _, τ₃ := 𝟙 _, comm₁₂ := by simp, comm₂₃ := by simp }
  have : Epi φ.τ₁ := inferInstanceAs (Epi v)
  (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 h

variable (E : SpectralSequence C (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 2)
  {d : ℤ} (hd : 2 ≤ d) (h0 : ∀ p q : ℤ, p ≠ 0 → p ≠ d → IsZero ((E.page 2).X (p, q)))

include hd h0

/-- Every differential $d^r$ ($r \ge 2$, $r \neq d$) vanishes when $E^2$ is concentrated in
columns $0$ and $d \ge 2$. -/
theorem twoColumn_page_d_eq_zero (r : ℤ) (hr2 : 2 ≤ r) (hrd : r < d ∨ d < r) (pq pq' : ℤ × ℤ) :
    (E.page r hr2).d pq pq' = 0 := by
  by_cases hrel : (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).Rel pq pq'
  · rw [rel_homologicalUp_iff] at hrel
    by_cases hp : pq.1 = 0 ∨ pq.1 = d
    · have hp' : pq'.1 ≠ 0 ∧ pq'.1 ≠ d := by omega
      exact E.page_d_eq_zero_of_le le_rfl (Or.inr (h0 pq'.1 pq'.2 hp'.1 hp'.2)) r hr2
    · push Not at hp; exact E.page_d_eq_zero_of_le le_rfl (Or.inl (h0 pq.1 pq.2 hp.1 hp.2)) r hr2
  · exact (E.page r hr2).shape pq pq' hrel

/-- Every object at $(p, q)$ on page $d$ is canonically isomorphic to that on page $2$. -/
def twoColumnPageXIsoPageTwo (p q : ℤ) : (E.page d hd).X (p, q) ≅ (E.page 2).X (p, q) :=
  pageXIsoOfPageDEqZero E le_rfl hd
    (fun s hs hsd pq pq' ↦ twoColumn_page_d_eq_zero E hd h0 s hs (Or.inl hsd) pq pq') (p, q)

/-- Canonical survival isomorphism $E^r_{p, q} \cong E^{d+1}_{p, q}$ for $r \ge d + 1$. -/
def twoColumnPageXIsoPageSucc (r : ℤ) (hr : d + 1 ≤ r) (p q : ℤ) :
    (E.page r (by omega)).X (p, q) ≅ (E.page (d + 1) (by omega)).X (p, q) :=
  pageXIsoOfPageDEqZero E (by omega) hr
    (fun s _ _ pq pq' ↦ twoColumn_page_d_eq_zero E hd h0 s (by omega) (Or.inr (by omega)) pq pq')
    (p, q)

private lemma page_d_eq_zero_of_ne (pq pq' : ℤ × ℤ) (h : pq.1 = 0 ∨ pq'.1 = d) :
    (E.page d hd).d pq pq' = 0 := by
  by_cases hrel : (ComplexShape.up' (⟨-d, d - 1⟩ : ℤ × ℤ)).Rel pq pq'
  · rw [rel_homologicalUp_iff] at hrel
    rcases h with hp0 | hp'd
    · exact E.page_d_eq_zero_of_le le_rfl (Or.inr (h0 _ _ (by omega) (by omega))) d hd
    · exact E.page_d_eq_zero_of_le le_rfl (Or.inl (h0 _ _ (by omega) (by omega))) d hd
  · exact (E.page d hd).shape pq pq' hrel

omit hd h0 in
private lemma rel_col_d_to_zero (q : ℤ) :
    (ComplexShape.up' (⟨-d, d - 1⟩ : ℤ × ℤ)).Rel (d, q) (0, q + d - 1) := by
  rw [rel_homologicalUp_iff]; omega

/-- Transported differential $\tilde{d}^d_q : E^2_{d, q} \longrightarrow E^2_{0, q + d - 1}$. -/
def twoColumnTransgression (q : ℤ) : (E.page 2).X (d, q) ⟶ (E.page 2).X (0, q + d - 1) :=
  (twoColumnPageXIsoPageTwo E hd h0 d q).inv ≫
    (E.page d hd).d (d, q) (0, q + d - 1) ≫ (twoColumnPageXIsoPageTwo E hd h0 0 (q + d - 1)).hom

/-- Definitional formula for `twoColumnTransgression`. -/
lemma twoColumnTransgression_def (q : ℤ) :
    twoColumnTransgression E hd h0 q = (twoColumnPageXIsoPageTwo E hd h0 d q).inv ≫
      (E.page d hd).d (d, q) (0, q + d - 1) ≫
      (twoColumnPageXIsoPageTwo E hd h0 0 (q + d - 1)).hom := by rw [twoColumnTransgression]

/-- Canonical kernel monomorphism $E^{d+1}_{d, q} \longrightarrow E^2_{d, q}$. -/
def twoColumnFourTermIn (q : ℤ) : (E.page (d + 1) (by omega)).X (d, q) ⟶ (E.page 2).X (d, q) :=
  (E.iso d (d + 1) (d, q) rfl hd).inv ≫
    ((E.page d hd).isoHomologyπ _ (d, q) rfl (page_d_eq_zero_of_ne E hd h0 _ _ (Or.inr rfl))).inv ≫
    (E.page d hd).iCycles (d, q) ≫ (twoColumnPageXIsoPageTwo E hd h0 d q).hom

/-- Canonical cokernel epimorphism $E^2_{0, q + d - 1} \longrightarrow E^{d+1}_{0, q + d - 1}$. -/
def twoColumnFourTermOut (q : ℤ) :
    (E.page 2).X (0, q + d - 1) ⟶ (E.page (d + 1) (by omega)).X (0, q + d - 1) :=
  (twoColumnPageXIsoPageTwo E hd h0 0 (q + d - 1)).inv ≫ (E.page d hd).pOpcycles (0, q + d - 1) ≫
    ((E.page d hd).isoHomologyι (0, q + d - 1) _ rfl
      (page_d_eq_zero_of_ne E hd h0 _ _ (Or.inl rfl))).inv ≫
    (E.iso d (d + 1) (0, q + d - 1) rfl hd).hom

/-- `twoColumnFourTermIn` is a monomorphism. -/
instance mono_twoColumnFourTermIn (q : ℤ) : Mono (twoColumnFourTermIn E hd h0 q) := by
  dsimp only [twoColumnFourTermIn]; infer_instance

/-- `twoColumnFourTermOut` is an epimorphism. -/
instance epi_twoColumnFourTermOut (q : ℤ) : Epi (twoColumnFourTermOut E hd h0 q) := by
  dsimp only [twoColumnFourTermOut]; infer_instance

/-- The composite of `twoColumnFourTermIn` with `twoColumnTransgression` vanishes. -/
@[simp]
lemma twoColumnFourTermIn_comp_transgression (q : ℤ) :
    twoColumnFourTermIn E hd h0 q ≫ twoColumnTransgression E hd h0 q = 0 := by
  simp [twoColumnFourTermIn, twoColumnTransgression]

/-- The composite of `twoColumnTransgression` with `twoColumnFourTermOut` vanishes. -/
@[simp]
lemma transgression_comp_twoColumnFourTermOut (q : ℤ) :
    twoColumnTransgression E hd h0 q ≫ twoColumnFourTermOut E hd h0 q = 0 := by
  simp [twoColumnTransgression, twoColumnFourTermOut]

/-- Exactness of $E^{d+1}_{d, q} \longrightarrow E^2_{d, q} \longrightarrow E^2_{0, q + d - 1}$. -/
theorem twoColumn_exact_in_d (q : ℤ) :
    (ShortComplex.mk _ _ (twoColumnFourTermIn_comp_transgression E hd h0 q)).Exact :=
  ShortComplex.exact_of_iso (ShortComplex.isoMk
    (((E.page d hd).isoHomologyπ _ (d, q) rfl (page_d_eq_zero_of_ne E hd h0 _ _ (Or.inr rfl))) ≪≫
      E.iso d (d + 1) (d, q) rfl hd)
    (twoColumnPageXIsoPageTwo E hd h0 d q) (twoColumnPageXIsoPageTwo E hd h0 0 (q + d - 1))
    (by simp [twoColumnFourTermIn]) (by simp [twoColumnTransgression]))
    (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk ((E.page d hd).iCycles (d, q)) ((E.page d hd).d (d, q) (0, q + d - 1))
        ((E.page d hd).iCycles_d (d, q) (0, q + d - 1)))
      ((E.page d hd).cyclesIsKernel (d, q) (0, q + d - 1)
        ((ComplexShape.up' (⟨-d, d - 1⟩ : ℤ × ℤ)).next_eq' (rel_col_d_to_zero q))))

/-- Exactness of $E^2_{d, q} \to E^2_{0, q + d - 1} \to E^{d+1}_{0, q + d - 1}$. -/
theorem twoColumn_exact_d_out (q : ℤ) :
    (ShortComplex.mk _ _ (transgression_comp_twoColumnFourTermOut E hd h0 q)).Exact :=
  ShortComplex.exact_of_iso (ShortComplex.isoMk
    (twoColumnPageXIsoPageTwo E hd h0 d q) (twoColumnPageXIsoPageTwo E hd h0 0 (q + d - 1))
    (((E.page d hd).isoHomologyι (0, q + d - 1) _ rfl
      (page_d_eq_zero_of_ne E hd h0 _ _ (Or.inl rfl))).symm ≪≫
      E.iso d (d + 1) (0, q + d - 1) rfl hd)
    (by simp [twoColumnTransgression]) (by simp [twoColumnFourTermOut]))
    (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk ((E.page d hd).d (d, q) (0, q + d - 1))
        ((E.page d hd).pOpcycles (0, q + d - 1)) ((E.page d hd).d_pOpcycles (d, q) (0, q + d - 1)))
      ((E.page d hd).opcyclesIsCokernel (d, q) (0, q + d - 1)
        ((ComplexShape.up' (⟨-d, d - 1⟩ : ℤ × ℤ)).prev_eq' (rel_col_d_to_zero q))))

section SplicedWang

variable {H : ℤ → C}
  (ι : ∀ n : ℤ, (E.page (d + 1) (by omega)).X (0, n) ⟶ H n)
  (π : ∀ n : ℤ, H n ⟶ (E.page (d + 1) (by omega)).X (d, n - d))

/-- Spliced Wang map $H_n \longrightarrow E^2_{d, n - d}$. -/
def twoColumnWangProj (n : ℤ) : H n ⟶ (E.page 2).X (d, n - d) :=
  π n ≫ twoColumnFourTermIn E hd h0 (n - d)

/-- Spliced Wang map $E^2_{0, q + d - 1} \longrightarrow H_{q + d - 1}$. -/
def twoColumnWangIncl (q : ℤ) : (E.page 2).X (0, q + d - 1) ⟶ H (q + d - 1) :=
  twoColumnFourTermOut E hd h0 q ≫ ι (q + d - 1)

/-- Definitional formula for `twoColumnWangProj`. -/
lemma twoColumnWangProj_def (n : ℤ) :
    twoColumnWangProj E hd h0 π n = π n ≫ twoColumnFourTermIn E hd h0 (n - d) := by
  rw [twoColumnWangProj]

/-- Definitional formula for `twoColumnWangIncl`. -/
lemma twoColumnWangIncl_def (q : ℤ) :
    twoColumnWangIncl E hd h0 ι q = twoColumnFourTermOut E hd h0 q ≫ ι (q + d - 1) := by
  rw [twoColumnWangIncl]

/-- The composite of the abutment inclusion `ι n` with `twoColumnWangProj` vanishes. -/
lemma ι_comp_twoColumnWangProj (hιπ : ∀ n : ℤ, ι n ≫ π n = 0) (n : ℤ) :
    ι n ≫ twoColumnWangProj E hd h0 π n = 0 := by
  rw [twoColumnWangProj_def, ← Category.assoc, hιπ n, zero_comp]

/-- The composite of `twoColumnWangProj` with `twoColumnTransgression` vanishes. -/
lemma twoColumnWangProj_comp_transgression (n : ℤ) :
    twoColumnWangProj E hd h0 π n ≫ twoColumnTransgression E hd h0 (n - d) = 0 := by
  rw [twoColumnWangProj_def, Category.assoc, twoColumnFourTermIn_comp_transgression, comp_zero]

/-- The composite of `twoColumnTransgression` with `twoColumnWangIncl` vanishes. -/
lemma transgression_comp_twoColumnWangIncl (q : ℤ) :
    twoColumnTransgression E hd h0 q ≫ twoColumnWangIncl E hd h0 ι q = 0 := by
  rw [twoColumnWangIncl_def, ← Category.assoc, transgression_comp_twoColumnFourTermOut, zero_comp]

/-- The composite of `twoColumnWangIncl` with `twoColumnWangProj` vanishes. -/
lemma twoColumnWangIncl_comp_proj (hιπ : ∀ n : ℤ, ι n ≫ π n = 0) (q : ℤ) :
    twoColumnWangIncl E hd h0 ι q ≫ twoColumnWangProj E hd h0 π (q + d - 1) = 0 := by
  rw [twoColumnWangIncl_def, twoColumnWangProj_def, Category.assoc, ← Category.assoc (ι _),
    hιπ (q + d - 1), zero_comp, comp_zero]

/-- Exactness of the algebraic Wang sequence at $H_n$ (`E^{d+1}_{0, n} ⟶ H_n ⟶ E^2_{d, n - d}`). -/
theorem twoColumnWang_exact_abutment_left (hιπ : ∀ n : ℤ, ι n ≫ π n = 0)
    (habut : ∀ n : ℤ, (ShortComplex.mk (ι n) (π n) (hιπ n)).ShortExact) (n : ℤ) :
    (ShortComplex.mk _ _ (ι_comp_twoColumnWangProj E hd h0 ι π hιπ n)).Exact :=
  exact_comp_mono (habut n).exact (twoColumnFourTermIn E hd h0 (n - d)) _

/-- Exactness of the algebraic Wang sequence at $E^2_{d, n - d}$. -/
theorem twoColumnWang_exact_colD (hιπ : ∀ n : ℤ, ι n ≫ π n = 0)
    (habut : ∀ n : ℤ, (ShortComplex.mk (ι n) (π n) (hιπ n)).ShortExact) (n : ℤ) :
    (ShortComplex.mk _ _ (twoColumnWangProj_comp_transgression E hd h0 π n)).Exact := by
  have := (habut n).epi_g
  exact exact_epi_comp (twoColumn_exact_in_d E hd h0 (n - d)) (π n) _

/-- Exactness of the algebraic Wang sequence at $E^2_{0, q + d - 1}$. -/
theorem twoColumnWang_exact_colZero (hιπ : ∀ n : ℤ, ι n ≫ π n = 0)
    (habut : ∀ n : ℤ, (ShortComplex.mk (ι n) (π n) (hιπ n)).ShortExact) (q : ℤ) :
    (ShortComplex.mk _ _ (transgression_comp_twoColumnWangIncl E hd h0 ι q)).Exact := by
  have := (habut (q + d - 1)).mono_f
  exact exact_comp_mono (twoColumn_exact_d_out E hd h0 q) (ι (q + d - 1)) _

/-- Exactness of the algebraic Wang sequence at $H_{q + d - 1}$. -/
theorem twoColumnWang_exact_abutment_right (hιπ : ∀ n : ℤ, ι n ≫ π n = 0)
    (habut : ∀ n : ℤ, (ShortComplex.mk (ι n) (π n) (hιπ n)).ShortExact) (q : ℤ) :
    (ShortComplex.mk _ _ (twoColumnWangIncl_comp_proj E hd h0 ι π hιπ q)).Exact :=
  exact_epi_comp
    (exact_comp_mono (habut (q + d - 1)).exact (twoColumnFourTermIn E hd h0 (q + d - 1 - d))
      (ι_comp_twoColumnWangProj E hd h0 ι π hιπ (q + d - 1)))
    (twoColumnFourTermOut E hd h0 q) _

end SplicedWang
end TwoColumn
end CategoryTheory.SpectralSequence

/-! ## Topological Wang Long Exact Sequence for Serre Fibrations over $S^d$ -/

namespace TauCeti.TopCat

open CategoryTheory Limits Metric OnePoint Set Topology Topology.RelCWComplex AlgebraicTopology
open scoped unitInterval Topology.Homotopy

universe u

section FiberPathTransport

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B}

private abbrev unitIntervalTop : _root_.TopCat.{u} := _root_.TopCat.of (ULift.{u} I)

private def pathHom {a b : B} (γ : Path a b) : unitIntervalTop.{u} ⟶ B :=
  _root_.TopCat.ofHom (γ.toContinuousMap.comp ⟨ULift.down, continuous_uliftDown⟩)

private def intervalDeform (t₀ : unitIntervalTop.{u}) :
    C(I × unitIntervalTop.{u}, unitIntervalTop.{u}) where
  toFun q := ULift.up ⟨(1 - (q.1 : ℝ)) * (q.2.down : ℝ) + (q.1 : ℝ) * (t₀.down : ℝ), by
    have := q.1.2.1; have := q.1.2.2; have := q.2.down.2.1; have := q.2.down.2.2
    have := t₀.down.2.1; have := t₀.down.2.2; constructor <;> nlinarith⟩
  continuous_toFun := by fun_prop

private lemma isZero_pullback_endpoint (hp : serreFibrations p) (R : Type u) [Ring R]
    {a b : B} (γ : Path a b) (t₀ : unitIntervalTop.{u}) (m : ℕ) :
    IsZero ((TopPair.ofSubset (_root_.TopCat.pullbackFst (pathHom γ) p ⁻¹'
      ({t₀} : Set unitIntervalTop.{u}))).singularHomology (ModuleCat.of R R) m) :=
  isZero_singularHomology_preimage_of_deformation
    (mem_serreFibrations_pullbackFst hp (pathHom γ)) (intervalDeform t₀)
    (fun z ↦ ULift.ext (Subtype.ext (by
      change (1 - 0) * (z.down : ℝ) + 0 * (t₀.down : ℝ) = z.down; ring)))
    (fun z ↦ by
      rw [mem_singleton_iff]; exact ULift.ext (Subtype.ext (by
        change (1 - 1) * (z.down : ℝ) + 1 * (t₀.down : ℝ) = t₀.down; ring)))
    (fun s z hz ↦ by
      rw [mem_singleton_iff] at hz ⊢; subst hz; exact ULift.ext (Subtype.ext (by
        change (1 - (s : ℝ)) * (z.down : ℝ) + (s : ℝ) * (z.down : ℝ) = z.down; ring)))
    (ModuleCat.of R R) m

/-- Transport isomorphism $H_m(p^{-1}(a); R) \cong H_m(p^{-1}(b); R)$ on singular homology of the
fibers of a Serre fibration $p : E \longrightarrow B$ along $\gamma : a \leadsto b$ in $B$. -/
def fiberSingularHomologyIsoOfPath (hp : serreFibrations p) (R : Type u) [Ring R]
    {a b : B} (γ : Path a b) (m : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).obj (p.fiber a) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).obj (p.fiber b) := by
  let q := _root_.TopCat.pullbackFst (pathHom γ) p
  let t0 : unitIntervalTop.{u} := ULift.up (0 : I)
  let t1 : unitIntervalTop.{u} := ULift.up (1 : I)
  have hiso : ∀ t : unitIntervalTop.{u},
      IsIso (((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).map
        (q.fiberι t)) := fun t ↦ by
    have hmap : (TopPair.ofSubset (q ⁻¹' ({t} : Set unitIntervalTop.{u}))).map = q.fiberι t := by
      ext x; exact (TopCat.Hom.fiberι_apply q t x).symm
    rw [singularHomologyFunctor_obj_map, ← hmap]
    exact TopPair.isIso_homologyMap_map_of_isZero _ (ModuleCat.of R R)
      (isZero_pullback_endpoint hp R γ t (m + 1)) (isZero_pullback_endpoint hp R γ t m)
  exact ((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).mapIso
      (eqToIso (by rw [show pathHom γ t0 = a from γ.source]) ≪≫
        (p.fiberPullbackFstIso (pathHom γ) t0).symm) ≪≫
    @asIso _ _ _ _ _ (hiso t0) ≪≫ (@asIso _ _ _ _ _ (hiso t1)).symm ≪≫
    ((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).mapIso
      (p.fiberPullbackFstIso (pathHom γ) t1 ≪≫
        eqToIso (by rw [show pathHom γ t1 = b from γ.target]))

end FiberPathTransport

section SphereBaseWang

private instance t2Space_topCatSphere (d : ℕ) : T2Space (_root_.TopCat.sphere.{u} d) :=
  TauCeti.t2Space_diskBoundary (d + 1)

private def onePointHomeomorphSphere (d : ℕ) (x₀ : _root_.TopCat.sphere.{u} d) :
    { φ : OnePoint (Fin d → ℝ) ≃ₜ _root_.TopCat.sphere.{u} d // φ ∞ = x₀ } := by
  let φ₀ : OnePoint (Fin d → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin (d + 1)))) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  let e₀ : _root_.TopCat.sphere.{u} d ≃ₜ _ := diskBoundaryHomeomorph.{u} (d + 1)
  let hex := MulAction.exists_smul_eq (EuclideanSpace ℝ (ULift.{u} (Fin (d + 1))) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (ULift.{u} (Fin (d + 1)))) (φ₀ ∞) (e₀ x₀)
  refine ⟨φ₀.trans ((LinearIsometryEquiv.unitSphereIsometryEquiv
    (Classical.choose hex)).toHomeomorph.trans e₀.symm), ?_⟩
  change e₀.symm (LinearIsometryEquiv.unitSphereIsometryEquiv (Classical.choose hex) (φ₀ ∞)) = x₀
  rw [LinearIsometryEquiv.unitSphereIsometryEquiv_apply_eq_smul, Classical.choose_spec hex]
  exact e₀.symm_apply_apply x₀

private abbrev SphereUnivCell (d m : ℕ) : Type u := ULift.{u} (PLift (m = 0) ⊕ PLift (m = d))

private def sphereUnivTopMap (d : ℕ) (x₀ : _root_.TopCat.sphere.{u} d) :
    PartialEquiv (Fin d → ℝ) (_root_.TopCat.sphere.{u} d) :=
  unitBallToOnePoint.trans (onePointHomeomorphSphere d x₀).1.toEquiv.toPartialEquiv

private def sphereUnivCellMap (d : ℕ) (x₀ : _root_.TopCat.sphere.{u} d) :
    (m : ℕ) → SphereUnivCell.{u} d m → PartialEquiv (Fin m → ℝ) (_root_.TopCat.sphere.{u} d)
  | _, ⟨.inl _⟩ => .single 0 x₀
  | _, ⟨.inr ⟨rfl⟩⟩ => sphereUnivTopMap d x₀

@[instance_reducible]
private def sphereUnivCWComplex (d : ℕ) (x₀ : _root_.TopCat.sphere.{u} d) :
    CWComplex (univ : Set (_root_.TopCat.sphere.{u} d)) :=
  CWComplex.mkFinite _ (SphereUnivCell.{u} d) (sphereUnivCellMap d x₀)
    (Filter.eventually_atTop.2 ⟨d + 1, fun _ _ ↦
      ⟨fun i ↦ by rcases i with ⟨⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩⟩ <;> omega⟩⟩) (fun _ ↦ inferInstance)
    (by rintro m ⟨⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩⟩; · ext x; simp [sphereUnivCellMap, Subsingleton.elim x 0]
        simp [sphereUnivCellMap, sphereUnivTopMap])
    (by rintro m ⟨⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩⟩; · exact continuousOn_const
        exact ((onePointHomeomorphSphere m x₀).1.continuous.comp
          continuous_unitBallToOnePoint).continuousOn)
    (by rintro m ⟨⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩⟩; · exact continuousOn_const
        simp only [sphereUnivCellMap, sphereUnivTopMap, PartialEquiv.coe_trans_symm,
          PartialEquiv.trans_target]
        exact continuousOn_unitBallToOnePoint_symm.comp
          (onePointHomeomorphSphere m x₀).1.symm.continuous.continuousOn fun _ hy ↦ hy.2)
    (by
      have hdisj : Disjoint (sphereUnivCellMap d x₀ 0 ⟨.inl ⟨rfl⟩⟩ '' ball 0 1)
          (sphereUnivCellMap d x₀ d ⟨.inr ⟨rfl⟩⟩ '' ball 0 1) := by
        refine disjoint_left.2 ?_
        rintro _ ⟨x, -, rfl⟩ ⟨y, hy, hxy⟩
        have hmem : unitBallToOnePoint y ∈ (unitBallToOnePoint (E := Fin d → ℝ)).target :=
          unitBallToOnePoint.map_source (by rwa [unitBallToOnePoint_source])
        rw [unitBallToOnePoint_target, mem_compl_singleton_iff] at hmem
        have hxy' : x₀ = (onePointHomeomorphSphere d x₀).1 (unitBallToOnePoint y) := by
          simpa [sphereUnivCellMap, sphereUnivTopMap, Subsingleton.elim x 0] using hxy.symm
        exact hmem ((onePointHomeomorphSphere d x₀).1.injective
          (hxy'.symm.trans (onePointHomeomorphSphere d x₀).2.symm))
      rintro ⟨m, ⟨⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩⟩⟩ - ⟨m', ⟨⟨⟨rfl⟩⟩ | ⟨⟨h'⟩⟩⟩⟩ - hne
      · exact absurd rfl hne
      · subst h'; exact hdisj
      · exact hdisj.symm
      · subst h'; exact absurd rfl hne)
    (by
      rintro m ⟨⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩⟩ x hx
      · exact ((sphere_eq_empty_of_subsingleton one_ne_zero).subset hx).elim
      · obtain _ | k := m
        · exact ((sphere_eq_empty_of_subsingleton one_ne_zero).subset hx).elim
        refine mem_iUnion₂.2 ⟨0, k.succ_pos, mem_iUnion.2 ⟨⟨.inl ⟨rfl⟩⟩, 0, by simp, ?_⟩⟩
        simp [sphereUnivCellMap, sphereUnivTopMap,
          unitBallToOnePoint_apply_of_one_le_norm (mem_sphere_zero_iff_norm.1 hx).ge,
          (onePointHomeomorphSphere (k + 1) x₀).2])
    (by
      refine subset_antisymm (subset_univ _) fun y _ ↦ ?_
      by_cases hy : y = x₀
      · exact mem_iUnion₂.2 ⟨0, ⟨.inl ⟨rfl⟩⟩, 0, by simp, hy.symm⟩
      · let φ := (onePointHomeomorphSphere d x₀).1
        have htarget : φ.symm y ∈ (unitBallToOnePoint (E := Fin d → ℝ)).target := by
          rw [unitBallToOnePoint_target, mem_compl_singleton_iff]
          exact fun h' ↦ hy ((φ.apply_symm_apply y).symm.trans
            ((congrArg φ h').trans (onePointHomeomorphSphere d x₀).2))
        refine mem_iUnion₂.2 ⟨d, ⟨.inr ⟨rfl⟩⟩, unitBallToOnePoint.symm (φ.symm y),
          ball_subset_closedBall (by simpa only [unitBallToOnePoint_source] using
            unitBallToOnePoint.map_target htarget), ?_⟩
        change φ (unitBallToOnePoint (unitBallToOnePoint.symm (φ.symm y))) = y
        rw [unitBallToOnePoint.right_inv htarget, φ.apply_symm_apply])

private lemma skeletonLT_sphereUnivCWComplex {d : ℕ} (x₀ : _root_.TopCat.sphere.{u} d)
    {k : ℕ∞} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    let _ := sphereUnivCWComplex d x₀
    (skeletonLT (univ : Set (_root_.TopCat.sphere.{u} d)) k :
      Set (_root_.TopCat.sphere.{u} d)) = {x₀} := by
  let _ := sphereUnivCWComplex d x₀
  have hmap0 : ∀ (m : ℕ) (hm : m = 0) (x : Fin m → ℝ),
      map (C := (univ : Set (_root_.TopCat.sphere.{u} d))) m
        (⟨.inl ⟨hm⟩⟩ : SphereUnivCell.{u} d m) x = x₀ := by rintro _ rfl _; rfl
  refine subset_antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 ?_)
  · obtain ⟨⟨⟩⟩ | ⟨m, hm, ⟨⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩⟩, hy⟩ := mem_skeletonLT_iff.1 hy
    · rwa [openCell_zero_eq_singleton, hmap0] at hy
    · exact absurd (hm.trans_le hkd) (lt_irrefl _)
  · exact skeletonLT_mono (by exact_mod_cast hk1) (closedCell_subset_skeletonLT 0
      (⟨.inl ⟨rfl⟩⟩ : SphereUnivCell.{u} d 0) (by rw [closedCell_zero_eq_singleton, hmap0]; rfl))

private lemma skeletonLT_top_sphereUnivCWComplex {d : ℕ} (x₀ : _root_.TopCat.sphere.{u} d) :
    let _ := sphereUnivCWComplex d x₀
    (skeletonLT (univ : Set (_root_.TopCat.sphere.{u} d)) ((d + 1 : ℕ) : ℕ∞) :
      Set (_root_.TopCat.sphere.{u} d)) = univ := by
  let _ := sphereUnivCWComplex d x₀
  refine subset_antisymm (subset_univ _) fun y hy ↦ ?_
  rw [← CWComplex.iUnion_openCell_eq_complex
    (C := (univ : Set (_root_.TopCat.sphere.{u} d)))] at hy
  obtain ⟨m, i, hy⟩ := mem_iUnion₂.1 hy
  have hle : m < d + 1 := by rcases (i : SphereUnivCell.{u} d m) with ⟨⟨⟨_⟩⟩ | ⟨⟨_⟩⟩⟩ <;> omega
  exact mem_skeletonLT_iff.2 (Or.inr ⟨m, by exact_mod_cast hle, i, hy⟩)

@[instance_reducible]
private def uniqueTopCellSphereUniv {d : ℕ} (hd : 1 ≤ d) (x₀ : _root_.TopCat.sphere.{u} d) :
    let _ := sphereUnivCWComplex d x₀
    Unique (cell (univ : Set (_root_.TopCat.sphere.{u} d)) d) where
  default := (⟨.inr ⟨rfl⟩⟩ : SphereUnivCell.{u} d d)
  uniq i := by rcases (i : SphereUnivCell.{u} d d) with ⟨⟨⟨_⟩⟩ | ⟨⟨_⟩⟩⟩ <;> [omega; rfl]

private def preimageSkeletonTopPairIso {X Y : _root_.TopCat.{u}} (p : X ⟶ Y) {A B : Set Y}
    (hAB : A ⊆ B) (hB : B = univ) (x₀ : Y) (hA : A = {x₀}) :
    TopPair.ofSubset (p ⁻¹' {x₀}) ≅ TopPair.ofInclusion (preimage_mono (f := p) hAB) where
  hom := TopPair.ofHom (_root_.TopCat.ofHom ⟨fun x ↦ ⟨x, hB ▸ mem_univ (p x)⟩, by fun_prop⟩)
    (_root_.TopCat.ofHom ⟨fun x ↦ ⟨x.1, hA ▸ x.2⟩, by fun_prop⟩) rfl
  inv := TopPair.ofHom (_root_.TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (_root_.TopCat.ofHom ⟨fun x ↦ ⟨x.1, hA ▸ x.2⟩, by fun_prop⟩) rfl
  hom_inv_id := by ext : 2 <;> rfl
  inv_hom_id := by ext : 2 <;> rfl

private def topPairSingularHomologyIso {P Q : TopPair.{u}} (e : P ≅ Q)
    (R : Type u) [Ring R] (n : ℕ) :
    P.singularHomology (ModuleCat.of R R) n ≅ Q.singularHomology (ModuleCat.of R R) n where
  hom := P.singularHomologyMap e.hom (ModuleCat.of R R) n
  inv := Q.singularHomologyMap e.inv (ModuleCat.of R R) n
  hom_inv_id := by
    rw [← TopPair.singularHomologyMap_comp, e.hom_inv_id, TopPair.singularHomologyMap_id]
  inv_hom_id := by
    rw [← TopPair.singularHomologyMap_comp, e.inv_hom_id, TopPair.singularHomologyMap_id]

/-- Connectivity of `TopCat.sphere d` below its dimension: $\pi_k(S^d, x_0)$ is subsingleton for
every $k < d$. -/
lemma subsingleton_homotopyGroup_topCatSphere {d k : ℕ} (hk : k < d)
    (x₀ : _root_.TopCat.sphere.{u} d) :
    Subsingleton (π_ k (_root_.TopCat.sphere.{u} d) x₀) := by
  let e := diskBoundaryHomeomorph.{u} (d + 1)
  exact (HomotopyGroup.homeomorphEquiv (N := Fin k) e x₀).subsingleton_congr.mpr
    (subsingleton_homotopyGroup_sphere_of_lt
      (finrank_euclideanSpace_ulift_fin (d + 1)) (N := Fin k) (by simpa using hk) (e x₀))

/-- For a Serre fibration $p : E \longrightarrow S^d$ ($d \ge 1$) and any point $x_0 \in S^d$, the
relative singular homology $H_m(E, p^{-1}(x_0); R)$ vanishes in all degrees $m < d$. -/
theorem isZero_singularHomology_preimage_sphere_singleton {d : ℕ} (hd : 1 ≤ d)
    {E : _root_.TopCat.{u}} {p : E ⟶ _root_.TopCat.sphere.{u} d} (hp : serreFibrations p)
    (x₀ : _root_.TopCat.sphere.{u} d) (R : Type u) [Ring R] {m : ℕ} (hm : m < d) :
    IsZero ((TopPair.ofSubset (p ⁻¹' {x₀})).singularHomology (ModuleCat.of R R) m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : d ≠ 0)
  let _ := sphereUnivCWComplex (k + 1) x₀
  exact (isZero_singularHomology_preimage_skeletonLT
    (C := (univ : Set (_root_.TopCat.sphere.{u} (k + 1)))) hp R
    (i := k) (k := ⊤) le_top (by omega : m ≤ k)).of_iso
    (topPairSingularHomologyIso
      (preimageSkeletonTopPairIso p (skeletonLT_mono le_top)
        (by simp : (skeletonLT (univ : Set (_root_.TopCat.sphere.{u} (k + 1))) ⊤ :
          Set (_root_.TopCat.sphere.{u} (k + 1))) = univ) x₀
        (skeletonLT_sphereUnivCWComplex x₀ (by exact_mod_cast Nat.succ_pos k) le_rfl)) R m)

/-- Canonical isomorphism $\Psi_m : H_{m+d}(E, p^{-1}(x_0); R) \cong H_m(p^{-1}(x_0); R)$ for a
Serre fibration $p : E \longrightarrow S^d$ ($d \ge 1$) and any basepoint $x_0 \in S^d$. -/
def preimageSphereSingletonSingularHomologyIso {d : ℕ} (hd : 1 ≤ d)
    {E : _root_.TopCat.{u}} (p : E ⟶ _root_.TopCat.sphere.{u} d) (hp : serreFibrations p)
    (x₀ : _root_.TopCat.sphere.{u} d) (R : Type u) [Ring R] (m : ℕ) :
    (TopPair.ofSubset (p ⁻¹' {x₀})).singularHomology (ModuleCat.of R R) (m + d) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).obj (p.fiber x₀) := by
  let _ := sphereUnivCWComplex d x₀
  let _ := uniqueTopCellSphereUniv hd x₀
  have : PathConnectedSpace (_root_.TopCat.sphere.{u} d) :=
    pathConnectedSpace_diskBoundary (by omega)
  let j₀ : cell (univ : Set (_root_.TopCat.sphere.{u} d)) d := default
  exact topPairSingularHomologyIso
      (preimageSkeletonTopPairIso p
        (skeletonLT_subset_skeletonLT_succ (univ : Set (_root_.TopCat.sphere.{u} d)) d)
        (skeletonLT_top_sphereUnivCWComplex x₀) x₀
        (skeletonLT_sphereUnivCWComplex x₀ (by exact_mod_cast hd) le_rfl)) R (m + d) ≪≫
    preimageSkeletonPairSingularHomologyIsoSigma
      (univ : Set (_root_.TopCat.sphere.{u} d)) hp R d m ≪≫
    coproductUniqueIso _ ≪≫
    fiberSingularHomologyIsoOfPath hp R (PathConnectedSpace.somePath (map d j₀ 0) x₀) m

/-- For a Serre fibration $p : E \longrightarrow S^d$ ($d \ge 2$), the fiber inclusion induces
isomorphisms $H_m(p^{-1}(x_0); R) \cong H_m(E; R)$ for $m < d - 1$. -/
theorem isIso_singularHomologyMap_sphere_fiberι {d : ℕ} (hd : 2 ≤ d)
    {E : _root_.TopCat.{u}} {p : E ⟶ _root_.TopCat.sphere.{u} d} (hp : serreFibrations p)
    (x₀ : _root_.TopCat.sphere.{u} d) (R : Type u) [Ring R] {m : ℕ} (hm : m < d - 1) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).map
      (p.fiberι x₀)) :=
  isIso_singularHomologyMap_fiberι R hp
    (n := d - 1) (fun _ _ ↦ subsingleton_homotopyGroup_topCatSphere (by omega) x₀) hm

/-- For a Serre fibration $p : E \longrightarrow S^d$ ($d \ge 1$), the fiber inclusion induces
epimorphisms $H_m(p^{-1}(x_0); R) \twoheadrightarrow H_m(E; R)$ for $m \le d - 1$. -/
theorem epi_singularHomologyMap_sphere_fiberι {d : ℕ} (hd : 1 ≤ d)
    {E : _root_.TopCat.{u}} {p : E ⟶ _root_.TopCat.sphere.{u} d} (hp : serreFibrations p)
    (x₀ : _root_.TopCat.sphere.{u} d) (R : Type u) [Ring R] {m : ℕ} (hm : m ≤ d - 1) :
    Epi (((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).map
      (p.fiberι x₀)) :=
  epi_singularHomologyMap_fiberι R hp
    (n := d - 1) (fun _ _ ↦ subsingleton_homotopyGroup_topCatSphere (by omega) x₀) hm

private lemma toSSetPair_right_homology_eq {X Y : _root_.TopCat.{u}} (p : X ⟶ Y) (y : Y)
    (R : Type u) [Ring R] (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).obj X =
      (TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' {y}))).right.homology
        (ModuleCat.of R R) k := rfl

private lemma toSSetPair_left_homology_eq {X Y : _root_.TopCat.{u}} (p : X ⟶ Y) (y : Y)
    (R : Type u) [Ring R] (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).obj (p.fiber y) =
      (TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' {y}))).left.homology
        (ModuleCat.of R R) k := rfl

private lemma homologyMap_fiberι_conj {X Y : _root_.TopCat.{u}} (p : X ⟶ Y) (y : Y)
    (R : Type u) [Ring R] (k : ℕ) :
    eqToHom (toSSetPair_left_homology_eq p y R k).symm ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).map (p.fiberι y) ≫
        eqToHom (toSSetPair_right_homology_eq p y R k) =
      SSet.homologyMap (TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' {y}))).hom
        (ModuleCat.of R R) k := by
  have hmap : (TopPair.ofSubset (p ⁻¹' {y})).map = p.fiberι y := by
    ext x; exact (TopCat.Hom.fiberι_apply p y x).symm
  refine ((conj_eqToHom_iff_heq _ _ (toSSetPair_left_homology_eq p y R k).symm
    (toSSetPair_right_homology_eq p y R k).symm).2 ?_).symm
  rw [singularHomologyFunctor_obj_map, ← hmap]; rfl

private lemma homologyMap_fiberι_comm {X Y : _root_.TopCat.{u}} (p : X ⟶ Y) (y : Y)
    (R : Type u) [Ring R] (k : ℕ) :
    eqToHom (toSSetPair_left_homology_eq p y R k).symm ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).map (p.fiberι y) =
      SSet.homologyMap (TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' {y}))).hom
        (ModuleCat.of R R) k ≫ eqToHom (toSSetPair_right_homology_eq p y R k).symm := by
  rw [← cancel_mono (eqToHom (toSSetPair_right_homology_eq p y R k)),
    Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    homologyMap_fiberι_conj]

section WangExact

variable {d : ℕ} (hd : 2 ≤ d) {E : _root_.TopCat.{u}} (p : E ⟶ _root_.TopCat.sphere.{u} d)
  (hp : serreFibrations p) (x₀ : _root_.TopCat.sphere.{u} d) (R : Type u) [Ring R] (m : ℕ)

/-- Wang projection $H_{m+d}(E; R) \longrightarrow H_m(p^{-1}(x_0); R)$ for a Serre fibration
$p : E \longrightarrow S^d$ ($d \ge 2$). -/
def wangProj :
    ((singularHomologyFunctor (ModuleCat.{u} R) (m + d)).obj (ModuleCat.of R R)).obj E ⟶
      ((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).obj (p.fiber x₀) :=
  eqToHom (toSSetPair_right_homology_eq p x₀ R (m + d)) ≫
    (TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' {x₀}))).homologyπ (ModuleCat.of R R) (m + d) ≫
    (preimageSphereSingletonSingularHomologyIso (by omega) p hp x₀ R m).hom

/-- Wang derivation $\theta_m : H_m(p^{-1}(x_0); R) \longrightarrow H_{m+d-1}(p^{-1}(x_0); R)$ for
a Serre fibration $p : E \longrightarrow S^d$ ($d \ge 2$). -/
def wangDerivation :
    ((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).obj (p.fiber x₀) ⟶
      ((singularHomologyFunctor (ModuleCat.{u} R) (m + d - 1)).obj (ModuleCat.of R R)).obj
        (p.fiber x₀) :=
  (preimageSphereSingletonSingularHomologyIso (by omega) p hp x₀ R m).inv ≫
    (TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' {x₀}))).homologyδ
      (ModuleCat.of R R) (m + d) (m + d - 1) (by omega) ≫
    eqToHom (toSSetPair_left_homology_eq p x₀ R (m + d - 1)).symm

/-- The composite of the induced fiber inclusion in homology with `wangProj` vanishes. -/
@[reassoc (attr := simp)]
lemma fiberι_comp_wangProj :
    ((singularHomologyFunctor (ModuleCat.{u} R) (m + d)).obj (ModuleCat.of R R)).map
        (p.fiberι x₀) ≫ wangProj hd p hp x₀ R m = 0 := by
  rw [wangProj, ← cancel_epi (eqToHom (toSSetPair_left_homology_eq p x₀ R (m + d)).symm),
    comp_zero]
  have h1 := homologyMap_fiberι_conj p x₀ R (m + d)
  simp only [← Category.assoc] at h1 ⊢
  rw [h1, (TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' {x₀}))).homologyMap_hom_homologyπ
    (ModuleCat.of R R) (m + d), zero_comp]

/-- The composite of `wangProj` with `wangDerivation` vanishes. -/
@[reassoc (attr := simp)]
lemma wangProj_comp_wangDerivation :
    wangProj hd p hp x₀ R m ≫ wangDerivation hd p hp x₀ R m = 0 := by
  dsimp only [wangProj, wangDerivation]
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc ((TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' {x₀}))).homologyπ ..),
    (TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' {x₀}))).comp_homologyδ
      (ModuleCat.of R R) (m + d) (m + d - 1) (by omega), zero_comp, comp_zero]

/-- The composite of `wangDerivation` with the induced fiber inclusion in homology vanishes. -/
@[reassoc (attr := simp)]
lemma wangDerivation_comp_fiberι :
    wangDerivation hd p hp x₀ R m ≫
      ((singularHomologyFunctor (ModuleCat.{u} R) (m + d - 1)).obj (ModuleCat.of R R)).map
        (p.fiberι x₀) = 0 := by
  rw [wangDerivation, Category.assoc, Category.assoc, homologyMap_fiberι_comm,
    ← Category.assoc ((TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' {x₀}))).homologyδ ..),
    (TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' {x₀}))).homologyδ_comp
      (ModuleCat.of R R) (m + d) (m + d - 1) (by omega), zero_comp, comp_zero]

/-- Exactness of the topological Wang sequence at $H_{m+d}(E; R)$. -/
theorem wang_exact_total :
    (ShortComplex.mk _ _ (fiberι_comp_wangProj hd p hp x₀ R m)).Exact := by
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk
    (eqToIso (toSSetPair_left_homology_eq p x₀ R (m + d)).symm)
    (eqToIso (toSSetPair_right_homology_eq p x₀ R (m + d)).symm)
    (preimageSphereSingletonSingularHomologyIso (by omega) p hp x₀ R m)
    (homologyMap_fiberι_comm p x₀ R (m + d)) ?_)
    ((TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' {x₀}))).homology_exact₂
      (ModuleCat.of R R) (m + d))
  dsimp only [wangProj]; rw [eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Exactness of the topological Wang sequence at $H_m(p^{-1}(x_0); R)$. -/
theorem wang_exact_proj_derivation :
    (ShortComplex.mk _ _ (wangProj_comp_wangDerivation hd p hp x₀ R m)).Exact := by
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk
    (eqToIso (toSSetPair_right_homology_eq p x₀ R (m + d)).symm)
    (preimageSphereSingletonSingularHomologyIso (by omega) p hp x₀ R m)
    (eqToIso (toSSetPair_left_homology_eq p x₀ R (m + d - 1)).symm) ?_ ?_)
    ((TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' {x₀}))).homology_exact₃
      (ModuleCat.of R R) (m + d) (m + d - 1) (by omega))
  · dsimp only [wangProj]; rw [eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · dsimp only [wangDerivation]; rw [Iso.hom_inv_id_assoc, eqToIso.hom]

/-- Exactness of the topological Wang sequence at $H_{m+d-1}(p^{-1}(x_0); R)$. -/
theorem wang_exact_derivation_fiberι :
    (ShortComplex.mk _ _ (wangDerivation_comp_fiberι hd p hp x₀ R m)).Exact := by
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk
    (preimageSphereSingletonSingularHomologyIso (by omega) p hp x₀ R m)
    (eqToIso (toSSetPair_left_homology_eq p x₀ R (m + d - 1)).symm)
    (eqToIso (toSSetPair_right_homology_eq p x₀ R (m + d - 1)).symm)
    ?_ (homologyMap_fiberι_comm p x₀ R (m + d - 1)))
    ((TopPair.toSSetPair.obj (TopPair.ofSubset (p ⁻¹' {x₀}))).homology_exact₁
      (ModuleCat.of R R) (m + d) (m + d - 1) (by omega))
  dsimp only [wangDerivation]; rw [Iso.hom_inv_id_assoc, eqToIso.hom]

end WangExact

end SphereBaseWang

/-! ## Homology and Cohomology Modules of Loop Spheres $\Omega S^{n+1}$ -/

section LoopSphere

private abbrev loopSphereTop (n : ℕ) (x₀ : _root_.TopCat.sphere.{u} (n + 1)) : _root_.TopCat.{u} :=
  _root_.TopCat.of (Ω (_root_.TopCat.sphere.{u} (n + 1)) x₀)

private abbrev loopSpherePathProj (n : ℕ) (x₀ : _root_.TopCat.sphere.{u} (n + 1)) :
    _root_.TopCat.of
      (MappingPathFiber (ContinuousMap.id (_root_.TopCat.sphere.{u} (n + 1))) x₀) ⟶
      _root_.TopCat.sphere.{u} (n + 1) :=
  _root_.TopCat.ofHom
    (MappingPathFiber.proj (ContinuousMap.id (_root_.TopCat.sphere.{u} (n + 1))) x₀)

private lemma serreFibrations_loopSpherePathProj (n : ℕ)
    (x₀ : _root_.TopCat.sphere.{u} (n + 1)) : serreFibrations (loopSpherePathProj n x₀) :=
  (MappingPathFiber.isHurewiczFibration_proj.{0}
    (ContinuousMap.id (_root_.TopCat.sphere.{u} (n + 1))) x₀).mem_serreFibrations

private def loopSphereFiberIso (n : ℕ) (x₀ : _root_.TopCat.sphere.{u} (n + 1)) :
    (loopSpherePathProj n x₀).fiber x₀ ≅ loopSphereTop n x₀ :=
  _root_.TopCat.isoOfHomeo (MappingPathFiber.projFiberHomeomorphPath
    (ContinuousMap.id (_root_.TopCat.sphere.{u} (n + 1))) x₀ x₀)

/-- For $n \ge 1$, the based loop space $\Omega S^{n+1}$ of `TopCat.sphere (n + 1)` is
path-connected, since $S^{n+1}$ is simply connected. -/
theorem pathConnectedSpace_loopSpace_topCatSphere {n : ℕ} (hn : 1 ≤ n)
    (x₀ : _root_.TopCat.sphere.{u} (n + 1)) :
    PathConnectedSpace (Ω (_root_.TopCat.sphere.{u} (n + 1)) x₀) := by
  let p := loopSpherePathProj n x₀
  let e₀ : p.fiber x₀ := ⟨⟨(x₀, ContinuousMap.const I x₀), rfl, rfl⟩,
    MappingPathFiber.proj_apply _ _ _⟩
  have hconn : (p.fiberι x₀).hom.IsNConnected 1 :=
    isNConnected_fiberι_of_mem_serreFibrations (serreFibrations_loopSpherePathProj n x₀)
      fun _ _ ↦ subsingleton_homotopyGroup_topCatSphere (by omega) x₀
  have : Subsingleton (π_ 0 _ e₀.1) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero e₀.1).1 inferInstance
  exact @Homeomorph.pathConnectedSpace _ _ _ _
    ((pathConnectedSpace_iff_subsingleton_homotopyGroup_zero e₀).2
      (hconn.map_injective (Fin 0) (by simp) e₀).subsingleton)
    (MappingPathFiber.projFiberHomeomorphPath
      (ContinuousMap.id (_root_.TopCat.sphere.{u} (n + 1))) x₀ x₀)

/-- Periodicity isomorphism $H_m(\Omega S^{n+1}; R) \cong H_{m+n}(\Omega S^{n+1}; R)$ ($n \ge 1$)
induced by the Wang derivation of the contractible path-loop fibration. -/
def loopSphereSingularHomologyPeriodIso {n : ℕ} (hn : 1 ≤ n)
    (x₀ : _root_.TopCat.sphere.{u} (n + 1)) (R : Type u) [Ring R] (m : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).obj
        (_root_.TopCat.of (Ω (_root_.TopCat.sphere.{u} (n + 1)) x₀)) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) (m + n)).obj (ModuleCat.of R R)).obj
        (_root_.TopCat.of (Ω (_root_.TopCat.sphere.{u} (n + 1)) x₀)) := by
  let p := loopSpherePathProj n x₀; have hp := serreFibrations_loopSpherePathProj n x₀
  have hd : 2 ≤ n + 1 := by omega
  have hz := fun k (hk : k ≠ 0) ↦
    isZero_singularHomologyFunctor_of_contractibleSpace (n := k) (ModuleCat.of R R)
      (_root_.TopCat.of (MappingPathFiber (ContinuousMap.id _) x₀)) hk
  have : Mono (wangDerivation hd p hp x₀ R m) :=
    (wang_exact_proj_derivation hd p hp x₀ R m).mono_g ((hz _ (by omega)).eq_of_src _ _)
  have : Epi (wangDerivation hd p hp x₀ R m) :=
    (wang_exact_derivation_fiberι hd p hp x₀ R m).epi_f ((hz _ (by omega)).eq_of_tgt _ _)
  have hiso : IsIso (wangDerivation hd p hp x₀ R m) := isIso_of_mono_of_epi _
  exact ((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).mapIso
      (loopSphereFiberIso n x₀).symm ≪≫
    @asIso _ _ _ _ _ hiso ≪≫ eqToIso (by rw [show m + (n + 1) - 1 = m + n by omega]) ≪≫
    ((singularHomologyFunctor (ModuleCat.{u} R) (m + n)).obj (ModuleCat.of R R)).mapIso
      (loopSphereFiberIso n x₀)

private def loopSphereSingularHomologyMulIso {n : ℕ} (hn : 1 ≤ n)
    (x₀ : _root_.TopCat.sphere.{u} (n + 1)) (R : Type u) [Ring R] : (q : ℕ) →
    ((singularHomologyFunctor (ModuleCat.{u} R) (n * q)).obj (ModuleCat.of R R)).obj
      (loopSphereTop n x₀) ≅ ModuleCat.of R R
  | 0 =>
    have : PathConnectedSpace (loopSphereTop n x₀) :=
      pathConnectedSpace_loopSpace_topCatSphere hn x₀
    let pt : loopSphereTop n x₀ := Path.refl x₀
    eqToIso (by simp) ≪≫
      { hom := (loopSphereTop n x₀).singularHomology₀ε (ModuleCat.of R R)
        inv := singularHomology₀Section (ModuleCat.of R R) pt
        hom_inv_id := singularHomology₀ε_singularHomology₀Section (ModuleCat.of R R) pt
        inv_hom_id := singularHomology₀Section_singularHomology₀ε (ModuleCat.of R R) pt }
  | q + 1 => eqToIso (by rw [Nat.mul_succ]) ≪≫
      (loopSphereSingularHomologyPeriodIso hn x₀ R (n * q)).symm ≪≫
      loopSphereSingularHomologyMulIso hn x₀ R q

/-- When $n \mid k$, $H_k(\Omega S^{n+1}; R)$ ($n \ge 1$) is isomorphic to $R$. -/
def loopSphereSingularHomologyIsoOfDvd {n : ℕ} (hn : 1 ≤ n)
    (x₀ : _root_.TopCat.sphere.{u} (n + 1)) (R : Type u) [Ring R] {k : ℕ} (hk : n ∣ k) :
    ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).obj
        (_root_.TopCat.of (Ω (_root_.TopCat.sphere.{u} (n + 1)) x₀)) ≅ ModuleCat.of R R :=
  eqToIso (by rw [Nat.mul_div_cancel' hk]) ≪≫ loopSphereSingularHomologyMulIso hn x₀ R (k / n)

/-- When $n \nmid k$, $H_k(\Omega S^{n+1}; R)$ ($n \ge 1$) vanishes. -/
theorem isZero_loopSphereSingularHomology_of_not_dvd {n : ℕ} (hn : 1 ≤ n)
    (x₀ : _root_.TopCat.sphere.{u} (n + 1)) (R : Type u) [Ring R] {k : ℕ} (hk : ¬ (n ∣ k)) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).obj
      (_root_.TopCat.of (Ω (_root_.TopCat.sphere.{u} (n + 1)) x₀))) := by
  have haux : ∀ q r : ℕ, r ≠ 0 → r < n → IsZero (((singularHomologyFunctor (ModuleCat.{u} R)
      (r + n * q)).obj (ModuleCat.of R R)).obj (loopSphereTop n x₀)) := fun q r hr0 hrn ↦ by
    induction q with
    | zero =>
      have hiso := isIso_singularHomologyMap_sphere_fiberι (d := n + 1) (by omega)
        (serreFibrations_loopSpherePathProj n x₀) x₀ R (m := r) (by omega)
      simpa using ((isZero_singularHomologyFunctor_of_contractibleSpace
        (ModuleCat.of R R) _ hr0).of_iso (@asIso _ _ _ _ _ hiso)).of_iso
        (((singularHomologyFunctor (ModuleCat.{u} R) r).obj (ModuleCat.of R R)).mapIso
          (loopSphereFiberIso n x₀).symm)
    | succ q ih => exact ih.of_iso (eqToIso (by rw [Nat.mul_succ, ← add_assoc]) ≪≫
        (loopSphereSingularHomologyPeriodIso hn x₀ R (r + n * q)).symm)
  have hdiv : k % n + n * (k / n) = k := by rw [add_comm]; exact Nat.div_add_mod k n
  exact (haux (k / n) (k % n) (fun h0 ↦ hk (Nat.dvd_of_mod_eq_zero h0))
    (Nat.mod_lt k (by omega))).of_iso (eqToIso (by rw [hdiv]))

private lemma projective_loopSphereSingularHomology {n : ℕ} (hn : 1 ≤ n)
    (x₀ : _root_.TopCat.sphere.{u} (n + 1)) (R : Type u) [CommRing R] (j : ℕ) :
    Projective (((singularHomologyFunctor (ModuleCat.{u} R) j).obj (ModuleCat.of R R)).obj
      (loopSphereTop n x₀)) := by
  by_cases hj : n ∣ j
  · have : Module.Free R (((singularHomologyFunctor (ModuleCat.{u} R) j).obj
        (ModuleCat.of R R)).obj (loopSphereTop n x₀)) :=
      Module.Free.of_equiv (loopSphereSingularHomologyIsoOfDvd hn x₀ R hj).symm.toLinearEquiv
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis R _)
  · exact (isZero_loopSphereSingularHomology_of_not_dvd hn x₀ R hj).projective

/-- Kronecker equivalence $H^k(\Omega S^{n+1}; R) \simeq_R R$ when $n \mid k$ ($n \ge 1$). -/
def loopSphereSingularCohomologyEquivOfDvd {n : ℕ} (hn : 1 ≤ n)
    (x₀ : _root_.TopCat.sphere.{u} (n + 1)) (R : Type u) [CommRing R] {k : ℕ} (hk : n ∣ k) :
    (_root_.TopCat.of (Ω (_root_.TopCat.sphere.{u} (n + 1)) x₀)).singularCohomology
        (ModuleCat.of R R) R (ModuleCat.of R R) k ≃ₗ[R] R := by
  have := projective_loopSphereSingularHomology hn x₀ R
  exact ((_root_.TopCat.of (Ω (_root_.TopCat.sphere.{u} (n + 1)) x₀)
      |>.singularKroneckerEquivOfProjectiveHomology (ModuleCat.of R R) (ModuleCat.of R R) k).trans
    (Linear.homCongr R (loopSphereSingularHomologyIsoOfDvd hn x₀ R hk)
      (Iso.refl (ModuleCat.of R R)))).trans
    (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R R))

/-- Singular cohomology $H^k(\Omega S^{n+1}; R)$ vanishes when $n \nmid k$ ($n \ge 1$). -/
theorem isZero_loopSphereSingularCohomology_of_not_dvd {n : ℕ} (hn : 1 ≤ n)
    (x₀ : _root_.TopCat.sphere.{u} (n + 1)) (R : Type u) [CommRing R] {k : ℕ} (hk : ¬ (n ∣ k)) :
    IsZero ((_root_.TopCat.of (Ω (_root_.TopCat.sphere.{u} (n + 1)) x₀)).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) k) := by
  have := projective_loopSphereSingularHomology hn x₀ R
  have : Subsingleton (_ ⟶ ModuleCat.of R R) :=
    ⟨(isZero_loopSphereSingularHomology_of_not_dvd hn x₀ R hk).eq_of_src⟩
  have := ((_root_.TopCat.of (Ω (_root_.TopCat.sphere.{u} (n + 1)) x₀))
    |>.singularKronecker_bijective_of_projective_homology
      (ModuleCat.of R R) (ModuleCat.of R R) k).1.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- Non-vacuity witness: $H_{2k}(\Omega S^3; \mathbb{Z})$ is nontrivial for every $k$. -/
theorem nontrivial_loopSphere_three_singularHomology_int
    (x₀ : _root_.TopCat.sphere.{0} 3) (k : ℕ) :
    Nontrivial (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * k)).obj (ModuleCat.of ℤ ℤ)).obj
      (_root_.TopCat.of (Ω (_root_.TopCat.sphere.{0} 3) x₀))) :=
  (loopSphereSingularHomologyIsoOfDvd (n := 2) (by omega) x₀ ℤ
    (dvd_mul_right 2 k)).toLinearEquiv.toEquiv.nontrivial

/-- Non-vacuity witness: $H^k(\Omega S^2; \mathbb{Z})$ is nontrivial for every $k$. -/
theorem nontrivial_loopSphere_two_singularCohomology_int
    (x₀ : _root_.TopCat.sphere.{0} 2) (k : ℕ) :
    Nontrivial ((_root_.TopCat.of (Ω (_root_.TopCat.sphere.{0} 2) x₀)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) k) :=
  (loopSphereSingularCohomologyEquivOfDvd (n := 1) le_rfl x₀ ℤ (one_dvd k)).toEquiv.nontrivial

end LoopSphere
end TauCeti.TopCat
