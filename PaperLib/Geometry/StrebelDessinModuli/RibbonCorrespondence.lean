/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.StrebelDessinModuli.FourPoleModuli
public import PaperLib.Geometry.StrebelDessinModuli.SphereCriticalGraph
public import PaperLib.Geometry.StrebelDessinModuli.SubdivisionBelyiBridge

import PaperLib.Geometry.StrebelDessinModuli.BelyiSubdivision
import PaperLib.Geometry.StrebelDessinModuli.CoaxialCriticalGraph
import PaperLib.Geometry.StrebelDessinModuli.CombinatorialClassification
import PaperLib.Geometry.StrebelDessinModuli.ConformalRigidity
import PaperLib.Geometry.StrebelDessinModuli.InvolutionFactorization
import PaperLib.Geometry.StrebelDessinModuli.TetrahedralModuli

/-!
# Metric Ribbon Graph Correspondence and Grothendieck–Belyi Factorization

This module establishes the Grothendieck–Belyi free-involution quadratic factorization theorem on
the Riemann sphere `OnePoint ℂ` and derives consequences of the sphere Strebel–ribbon
correspondence (`sphereCriticalGraph`, `sphereCriticalLength`, and
`strebelFourSimpleZeroHomeomorph`), including nonemptiness of `StrebelFourSimpleZeroModuli`,
coaxial exhaustion and reality laws for two-double-zero four-pole Strebel differentials,
tetrahedral classification and quadratic Belyi factorization for unit-residue four-simple-zero
Strebel differentials, and the sharp `2d` vs `4d` Belyi degree dichotomy. Base-case and
hypothesis-sharpness examples are also included. All results are proved unconditionally under
standard Lean axioms.

## Main results

* `PaperLib.Geometry.StrebelDessinModuli.grothendieck_belyi_free_involution_factorization`:
  free-involution quadratic factorization for genus-`0` analytic Belyi pairs.
* `PaperLib.Geometry.StrebelDessinModuli.nonempty_strebelFourSimpleZeroModuli`:
  nonemptiness of `StrebelFourSimpleZeroModuli`.
* `PaperLib.Geometry.StrebelDessinModuli.exists_fourBanana_iso_of_isUnitTwoDoubleZeroStrebel`,
  `exists_isMobiusEquiv_realFourPole_of_isUnitTwoDoubleZeroStrebel`,
  `im_eq_zero_and_eq_realStrebelMu_of_isUnitTwoDoubleZeroStrebel`,
  `isStrebelOn_realFourPole`: coaxial four-banana exhaustion and real accessory law.
* `PaperLib.Geometry.StrebelDessinModuli.exists_tetrahedral_iso_of_isUnitFourSimpleZeroStrebel`,
  `exists_belyi_quadratic_factorization_of_isUnitFourSimpleZeroStrebel`:
  tetrahedral metric classification and quadratic Belyi factorization.
* `PaperLib.Geometry.StrebelDessinModuli.min_degree_le_of_strebelDifferential_smul`,
  `PaperLib.Geometry.StrebelDessinModuli.exists_belyi_strebelDifferential_degree_eq_min`:
  sharp `2d` vs `4d` Belyi degree lower bound and realization.

## References

* K. Strebel, *Quadratic Differentials*, Springer, 1984.
* J. L. Harer, "The virtual cohomological dimension of the mapping class group of an orientable
  surface", *Invent. Math.* **84** (1986), 157–176.
* M. Kontsevich, "Intersection theory on the moduli space of curves and the matrix Airy function",
  *Comm. Math. Phys.* **147** (1992), 1–23.
* L. Schneps (ed.), *The Grothendieck Theory of Dessins d'Enfants*, LMS Lecture Note Ser. **200**,
  Cambridge Univ. Press, 1994.
* M. Mulase and M. Penkava, "Ribbon graphs, quadratic differentials on Riemann surfaces, and
  algebraic curves defined over $\overline{\mathbb{Q}}$", *Asian J. Math.* **2** (1998), 875–919.
-/

public section

open Filter OnePoint Set TauCeti TauCeti.RiemannSurface
open scoped Manifold MatrixGroups

namespace PaperLib.Geometry.StrebelDessinModuli

/-! ### 1. Grothendieck–Belyi Free-Involution Factorization -/

section BelyiFactorization

/-- **Grothendieck–Belyi free-involution quadratic factorization on the Riemann sphere**
(Grothendieck 1984; Schneps 1994): if a genus-`0` analytic Belyi pair `P` on `OnePoint ℂ`
corresponds under the Grothendieck–Belyi bijection to a connected bipartite ribbon graph `Γ`
admitting a free involution `τ : Γ.Iso Γ`, then after Möbius normalization `P.β` factors through
the squaring map `z ↦ z^2` via an analytic Belyi pair `Q` of half the degree. -/
theorem grothendieck_belyi_free_involution_factorization
    (P : AnalyticBelyiPair.{0}) (e : P.X ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (Γ : BipartiteRibbonGraph.{0}) (hcard : Fintype.card Γ.E = degree P.β)
    (hconn : Γ.IsConnected)
    (hcorr : AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph (degree P.β)
      (Quotient.mk (AnalyticBelyiPair.isoSetoid.{0} (degree P.β)) ⟨P, rfl⟩) =
      Quotient.mk (BipartiteRibbonGraph.connectedIsoSetoid.{0} (degree P.β))
        ⟨⟨Γ, hcard⟩, hconn⟩)
    (hinv : ∃ τ : Γ.Iso Γ, Γ.IsFreeInvolution τ) :
    ∃ (g : GL (Fin 2) ℂ) (Q : AnalyticBelyiPair.{0})
      (eQ : Q.X ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ),
      2 * degree Q.β = degree P.β ∧
      ∀ z : ℂ, P.β (e.symm (g • (z : OnePoint ℂ))) =
        Q.β (eQ.symm ((z ^ 2 : ℂ) : OnePoint ℂ)) := by
  obtain ⟨σ, hσ_sq, hσ_ne⟩ :=
    exists_belyi_involution_of_ribbonGraph_freeInvolution P Γ hcard hconn hcorr hinv
  let φ : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
    e.symm.trans (σ.toDiffeomorph.trans e)
  have hφ_apply : ∀ x : OnePoint ℂ, φ x = e (σ (e.symm x)) := fun _ ↦ rfl
  have hσ_invol : ∀ x : P.X, σ (σ x) = x := fun x ↦ by
    have hx := congrArg (fun f : P.Iso P ↦ f x) hσ_sq
    simpa only [AnalyticBelyiPair.Iso.mul_apply, AnalyticBelyiPair.Iso.one_apply] using hx
  have hφ_sq : ∀ x : OnePoint ℂ, φ (φ x) = x := fun x ↦ by
    simp only [hφ_apply, Diffeomorph.symm_apply_apply, hσ_invol, Diffeomorph.apply_symm_apply]
  have hφ_ne : ∃ x : OnePoint ℂ, φ x ≠ x := by
    by_contra h
    push Not at h
    apply hσ_ne
    apply AnalyticBelyiPair.Iso.ext
    intro x
    have hx := h (e x)
    simp only [hφ_apply, Diffeomorph.symm_apply_apply] at hx
    rw [AnalyticBelyiPair.Iso.one_apply]
    exact e.injective hx
  obtain ⟨g, hg⟩ := exists_mobius_conj_neg_of_involution φ hφ_sq hφ_ne
  have heven : ∀ z : ℂ, P.β (e.symm (g • ((-z : ℂ) : OnePoint ℂ))) =
      P.β (e.symm (g • (z : OnePoint ℂ))) := fun z ↦ by
    have hgz := congrArg e.symm (hg z)
    simp only [hφ_apply, Diffeomorph.symm_apply_apply] at hgz
    rw [← hgz, σ.β_apply]
  obtain ⟨Q, eQ, hdeg, hfac⟩ := exists_factor_through_sq_of_even_belyi P e g heven
  exact ⟨g, Q, eQ, hdeg, hfac⟩

end BelyiFactorization

/-! ### 2. Four-Pole Classification, Moduli Nonemptiness, and Belyi Dichotomy -/

section Corollaries

/-- Nonemptiness of `StrebelFourSimpleZeroModuli`. -/
theorem nonempty_strebelFourSimpleZeroModuli : Nonempty StrebelFourSimpleZeroModuli :=
  ⟨strebelFourSimpleZeroHomeomorph.symm
    (Quotient.mk openSimplex3Mod3Setoid
      ⟨![1 / 3, 1 / 3, 1 / 3], fun i ↦ by fin_cases i <;> norm_num, by norm_num⟩)⟩

/-- Every unit-residue two-double-zero Strebel differential has critical metric ribbon graph
metric-isomorphic to `(fourBananaRibbonGraph, fourBananaWeight a b)` with `a, b > 0` and
`a + b = 1`. -/
theorem exists_fourBanana_iso_of_isUnitTwoDoubleZeroStrebel
    {q : QuadraticDifferential (OnePoint ℂ)} (hq : IsUnitTwoDoubleZeroStrebel q) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      PaperLib.RibbonGraph.AreMetricIso fourBananaRibbonGraph (fourBananaWeight a b)
        (sphereCriticalGraph q) (sphereCriticalLength q) := by
  classical
  obtain ⟨P, hPcard, hst, hZcard, hZord⟩ := hq
  obtain ⟨hconn, _, hmet, ⟨vZero, hvdeg⟩, ⟨fPole, hfperim⟩⟩ :=
    sphereCriticalGraph_spec q P (fun _ ↦ 1) (by omega) hst
  have hZset : (q.zeroFinset : Set (OnePoint ℂ)) =
      {z : OnePoint ℂ | (0 : WithTop ℤ) < q.order z} := by
    ext z; simp [QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top]
  have hV : (sphereCriticalGraph q).vertexCount = 2 := by
    rw [RibbonGraph.vertexCount_def, Fintype.card_congr vZero, Fintype.card_coe,
      ← Set.ncard_coe_finset, hZset, hZcard]
  have hdeg : ∀ v : (sphereCriticalGraph q).Vertex,
      (sphereCriticalGraph q).vertexDegree v = 4 := fun v ↦ by
    have hv := hvdeg v
    have hzpos : (0 : WithTop ℤ) < q.order (vZero v).1 :=
      (QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top).mp (vZero v).2
    rw [hZord (vZero v).1 hzpos] at hv
    have h4 : (((sphereCriticalGraph q).vertexDegree v : ℤ) : WithTop ℤ) =
        ((4 : ℤ) : WithTop ℤ) := hv.trans (by decide)
    exact_mod_cast WithTop.coe_injective h4
  have hF : (sphereCriticalGraph q).faceCount = 4 := by
    rw [RibbonGraph.faceCount_def, Fintype.card_congr fPole, Fintype.card_coe, hPcard]
  exact RibbonGraph.exists_fourBanana_iso_of_deg_four hconn hV hdeg hF hmet hfperim

/-- **Coaxial exhaustion of unit-residue two-double-zero Strebel differentials**: every
`IsUnitTwoDoubleZeroStrebel q` is Möbius-equivalent to `fourPoleQuadDiff w₀ (2 - 2 w₀)` for some
real parameter `w₀ ∈ [1/2, 1)`. -/
theorem exists_isMobiusEquiv_realFourPole_of_isUnitTwoDoubleZeroStrebel
    {q : QuadraticDifferential (OnePoint ℂ)} (hq : IsUnitTwoDoubleZeroStrebel q) :
    ∃ w₀ ∈ Set.Ico (1 / 2 : ℝ) 1,
      (fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))).IsMobiusEquiv q := by
  have ⟨P, hPcard, hst, _, _⟩ := hq
  obtain ⟨a, b, ha, hb, hab, hiso⟩ := exists_fourBanana_iso_of_isUnitTwoDoubleZeroStrebel hq
  obtain ⟨w₀, hw₀, hparam⟩ := exists_fourBananaWeightOfParam_iso ha hb hab
  obtain ⟨hst_w₀, hiso_w₀⟩ := sphereCriticalGraph_coaxialFourPole w₀ hw₀
  have hw₀0 : (w₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hw₀.1])
  have hw₀1 : (w₀ : ℂ) ≠ 1 := by exact_mod_cast (ne_of_lt hw₀.2)
  have hcomb : PaperLib.RibbonGraph.AreMetricIso
      (sphereCriticalGraph (fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))))
      (sphereCriticalLength (fourPoleQuadDiff (w₀ : ℂ) (2 - 2 * (w₀ : ℂ))))
      (sphereCriticalGraph q) (sphereCriticalLength q) :=
    (hiso_w₀.trans hparam).trans hiso
  exact ⟨w₀, hw₀, (sphereCriticalGraph_areMetricIso_iff_isMobiusEquiv _ q (fourPoleSet (w₀ : ℂ))
    P (fun _ ↦ 1) (fun _ ↦ 1) (by rw [card_fourPoleSet hw₀0 hw₀1]; norm_num) hst_w₀
    (by omega) hst).mp hcomb⟩

/-- **Coaxial reality and piecewise-linear accessory law**: if `fourPoleQuadDiff w μ` (`w ∉ {0, 1}`)
is a unit-residue two-double-zero Strebel differential, then `w ∈ ℝ` and `μ = realStrebelMu w.re`.
-/
theorem im_eq_zero_and_eq_realStrebelMu_of_isUnitTwoDoubleZeroStrebel
    {w μ : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (hq : IsUnitTwoDoubleZeroStrebel (fourPoleQuadDiff w μ)) :
    w.im = 0 ∧ μ = (realStrebelMu w.re : ℂ) := by
  obtain ⟨w₀, hw₀, hmob⟩ := exists_isMobiusEquiv_realFourPole_of_isUnitTwoDoubleZeroStrebel hq
  exact ⟨im_eq_zero_of_isMobiusEquiv_fourPole hw₀.1 hw₀.2 hw0 hw1 hmob,
    eq_realStrebelMu_of_isMobiusEquiv_fourPole hw₀.1 hw₀.2 hw0 hw1 hmob⟩

/-- **Global real coaxial Strebel family**: for every `x ∈ ℝ \ {0, 1}`, the explicit Legendre
differential `fourPoleQuadDiff x (realStrebelMu x)` is unit-residue Strebel on `fourPoleSet x`. -/
theorem isStrebelOn_realFourPole {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (fourPoleQuadDiff (x : ℂ) (realStrebelMu x : ℂ)).IsStrebelOn
      (fourPoleSet (x : ℂ)) (fun _ ↦ 1) := by
  let w₀ := realFourPoleFold x
  have hw₀ : w₀ ∈ Set.Ico (1 / 2 : ℝ) 1 := realFourPoleFold_mem_Ico x
  have hst₀ := (sphereCriticalGraph_coaxialFourPole w₀ hw₀).1
  obtain ⟨g, hg⟩ := isMobiusEquiv_realFourPoleFold hx0 hx1
  have hst_pb := hst₀.pullback_diffeomorph (mobiusDiffeomorph g)
  rw [← hg] at hst_pb
  have hxc0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have hxc1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx1
  have hPeq : (fourPoleSet (w₀ : ℂ)).map (mobiusDiffeomorph g).symm.toEquiv.toEmbedding =
      fourPoleSet (x : ℂ) := by
    ext p
    rw [← Finset.mem_coe, ← hst_pb.poleSet_eq, Set.mem_ofPred_eq]
    constructor
    · intro hlt
      by_contra hnot
      have hnn := (holomorphicAt_fourPoleQuadDiff_of_notMem (x : ℂ) (realStrebelMu x : ℂ)
        hnot).order_nonneg
      exact not_lt.mpr hnn hlt
    · intro hp
      rw [(isStrebelRingPole_fourPoleQuadDiff hxc0 hxc1 (realStrebelMu x : ℂ) hp).2.2.1]
      decide
  rw [hPeq] at hst_pb
  exact hst_pb

/-- Every unit-residue four-simple-zero Strebel differential has critical metric ribbon graph
metric-isomorphic to `(tetrahedralRibbonGraph, tetrahedralWeight a b c)` with `a, b, c > 0` and
`a + b + c = 1`. -/
theorem exists_tetrahedral_iso_of_isUnitFourSimpleZeroStrebel
    {q : QuadraticDifferential (OnePoint ℂ)} (hq : IsUnitFourSimpleZeroStrebel q) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
      PaperLib.RibbonGraph.AreMetricIso tetrahedralRibbonGraph (tetrahedralWeight a b c)
        (sphereCriticalGraph q) (sphereCriticalLength q) := by
  classical
  have ⟨P, hPcard, hst, hZcard⟩ := hq
  obtain ⟨hconn, _, hmet, ⟨vZero, hvdeg⟩, ⟨fPole, hfperim⟩⟩ :=
    sphereCriticalGraph_spec q P (fun _ ↦ 1) (by omega) hst
  have hZset : (q.zeroFinset : Set (OnePoint ℂ)) =
      {z : OnePoint ℂ | (0 : WithTop ℤ) < q.order z} := by
    ext z; simp [QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top]
  have hV : (sphereCriticalGraph q).vertexCount = 4 := by
    rw [RibbonGraph.vertexCount_def, Fintype.card_congr vZero, Fintype.card_coe,
      ← Set.ncard_coe_finset, hZset, hZcard]
  have htriv : (sphereCriticalGraph q).IsTrivalent := by
    rw [RibbonGraph.isTrivalent_iff]
    intro v
    have hv := hvdeg v
    have hzpos : (0 : WithTop ℤ) < q.order (vZero v).1 :=
      (QuadraticDifferential.mem_zeroFinset_iff hst.meromorphicAt hst.order_ne_top).mp (vZero v).2
    rw [hq.order_eq_one hzpos] at hv
    have h3 : (((sphereCriticalGraph q).vertexDegree v : ℤ) : WithTop ℤ) =
        ((3 : ℤ) : WithTop ℤ) := hv.trans (by decide)
    exact_mod_cast WithTop.coe_injective h3
  have hF : (sphereCriticalGraph q).faceCount = 4 := by
    rw [RibbonGraph.faceCount_def, Fintype.card_congr fPole, Fintype.card_coe, hPcard]
  exact RibbonGraph.exists_tetrahedral_iso_of_deg_three hconn hV htriv hF hmet hfperim

/-- **Quadratic Belyi factorization for unit-residue four-simple-zero Strebel differentials**: if
an analytic Belyi pair `P` on `OnePoint ℂ` satisfies
`P.strebelDifferential.MeromorphicEq (c • q.pullback e)` for `IsUnitFourSimpleZeroStrebel q`, then
after Möbius normalization `P.β` factors through the squaring map `z ↦ z^2` via an analytic Belyi
pair `Q` of half the degree. -/
theorem exists_belyi_quadratic_factorization_of_isUnitFourSimpleZeroStrebel
    (P : AnalyticBelyiPair.{0}) (e : P.X ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    {q : QuadraticDifferential (OnePoint ℂ)} (hq : IsUnitFourSimpleZeroStrebel q) {c : ℂ}
    (hsmul : P.strebelDifferential.MeromorphicEq (c • q.pullback e)) :
    ∃ (g : GL (Fin 2) ℂ) (Q : AnalyticBelyiPair.{0})
      (eQ : Q.X ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ),
      2 * degree Q.β = degree P.β ∧
      ∀ z : ℂ, P.β (e.symm (g • (z : OnePoint ℂ))) =
        Q.β (eQ.symm ((z ^ 2 : ℂ) : OnePoint ℂ)) := by
  have ⟨S, hScard, hst, _⟩ := hq
  obtain ⟨m, hm_pos, rfl, -⟩ :=
    AnalyticBelyiPair.exists_ramification_scale_of_strebelDifferential_smul P e hst hsmul
  obtain ⟨Γ, hcard, hconn, k, hk, hcorr, hlen, ⟨φ⟩⟩ :=
    exists_belyi_subdivision_of_strebelDifferential_meromorphicEq
      P e q S m (by omega) hst hm_pos hsmul
  obtain ⟨a, b, c', -, -, -, -, hisoT⟩ :=
    exists_tetrahedral_iso_of_isUnitFourSimpleZeroStrebel hq
  obtain ⟨ψ, hψ⟩ := (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mp hisoT
  have hψ' := (PaperLib.RibbonGraph.Iso.isMetricIso_iff ψ _ _).mp hψ
  let kT : tetrahedralRibbonGraph.Edge → ℕ := fun ed ↦ k (ψ.edgeEquiv ed)
  have hkT : ∀ ed, 0 < kT ed := fun ed ↦ hk (ψ.edgeEquiv ed)
  have hlenT : ∀ ed : tetrahedralRibbonGraph.Edge,
      tetrahedralWeight a b c' ed = (kT ed : ℝ) / (2 * (m : ℝ)) := fun ed ↦ by
    rw [← hψ' ed, hlen]
  let mCls : Fin 3 → ℕ := ![kT (tetrahedralRibbonGraph.edgeOf (0 : Fin 12)),
    kT (tetrahedralRibbonGraph.edgeOf (1 : Fin 12)),
    kT (tetrahedralRibbonGraph.edgeOf (2 : Fin 12))]
  have hmCls : ∀ d : Fin 12,
      kT (tetrahedralRibbonGraph.edgeOf d) = mCls (tetrahedralDartClass d) := fun d ↦ by
    have h2m : (2 * (m : ℝ)) ≠ 0 := by positivity
    have hval : ∀ u : Fin 12,
        ((kT (tetrahedralRibbonGraph.edgeOf u) : ℕ) : ℝ) =
          (2 * (m : ℝ)) * ![a, b, c'] (tetrahedralDartClass u) := fun u ↦ by
      have h := hlenT (tetrahedralRibbonGraph.edgeOf u)
      rw [tetrahedralWeight_edgeOf] at h
      field_simp [h2m] at h; linarith
    have heqR : ((kT (tetrahedralRibbonGraph.edgeOf d) : ℕ) : ℝ) =
        ((mCls (tetrahedralDartClass d) : ℕ) : ℝ) := by
      rw [hval d]
      have hv0 : ((kT (tetrahedralRibbonGraph.edgeOf (0 : Fin 12)) : ℕ) : ℝ) =
          (2 * (m : ℝ)) * a := by simpa using hval 0
      have hv1 : ((kT (tetrahedralRibbonGraph.edgeOf (1 : Fin 12)) : ℕ) : ℝ) =
          (2 * (m : ℝ)) * b := by simpa using hval 1
      have hv2 : ((kT (tetrahedralRibbonGraph.edgeOf (2 : Fin 12)) : ℕ) : ℝ) =
          (2 * (m : ℝ)) * c' := by simpa using hval 2
      generalize tetrahedralDartClass d = c
      fin_cases c
      · exact hv0.symm
      · exact hv1.symm
      · exact hv2.symm
    exact_mod_cast heqR
  have hlift : ((sphereCriticalGraph q).subdivide k hk).Iso
      (tetrahedralRibbonGraph.subdivide kT hkT) :=
    ψ.symm.liftSubdivide hk hkT fun ed ↦ by
      simp only [kT, PaperLib.RibbonGraph.Iso.edgeEquiv_symm, Equiv.apply_symm_apply]
  have hinv : ∃ τ : Γ.Iso Γ, Γ.IsFreeInvolution τ :=
    BipartiteRibbonGraph.exists_freeInvolution_of_tetrahedral_subdivide hkT hmCls
      (φ.trans hlift)
  exact grothendieck_belyi_free_involution_factorization P e Γ hcard hconn hcorr hinv

/-- **Sharp Belyi degree lower bound (`2d` vs `4d`)**: if a rational triple `r : Fin 3 → ℚ`
(`r_i > 0`, `r_0 + r_1 + r_2 = 1`) corresponds to `q` via `IsUnitFourSimpleZeroStrebel q` and
`AreMetricIso (sphereCriticalGraph q) (sphereCriticalLength q) K₄ (ratTetrahedralWeight r)`, then
any analytic Belyi pair `P` on `OnePoint ℂ` with `P.strebelDifferential.MeromorphicEq
(c • q.pullback e)` has degree at least `2d` (if `Even d`) or `4d` (if `Odd d`), where
`d = ratOpenSimplex3Denom r`. -/
theorem min_degree_le_of_strebelDifferential_smul
    (P : AnalyticBelyiPair.{0}) (e : P.X ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    {q : QuadraticDifferential (OnePoint ℂ)} (hq : IsUnitFourSimpleZeroStrebel q)
    {r : Fin 3 → ℚ} (hr_pos : ∀ i, 0 < r i) (hr_sum : r 0 + r 1 + r 2 = 1)
    (hiso : PaperLib.RibbonGraph.AreMetricIso (sphereCriticalGraph q) (sphereCriticalLength q)
      tetrahedralRibbonGraph (ratTetrahedralWeight r))
    {c : ℂ} (hsmul : P.strebelDifferential.MeromorphicEq (c • q.pullback e)) :
    (if Even (ratOpenSimplex3Denom r) then 2 * ratOpenSimplex3Denom r
      else 4 * ratOpenSimplex3Denom r) ≤ degree P.β := by
  have ⟨S, hScard, hst, _⟩ := hq
  obtain ⟨m, hm_pos, rfl, -⟩ :=
    AnalyticBelyiPair.exists_ramification_scale_of_strebelDifferential_smul P e hst hsmul
  obtain ⟨Γ, hcard, -, k, hk, -, hlen, ⟨φ⟩⟩ :=
    exists_belyi_subdivision_of_strebelDifferential_meromorphicEq
      P e q S m (by omega) hst hm_pos hsmul
  obtain ⟨ψ, hψ⟩ := (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mp hiso
  have hψ' := (PaperLib.RibbonGraph.Iso.isMetricIso_iff ψ _ _).mp hψ
  let kT : tetrahedralRibbonGraph.Edge → ℕ := fun ed ↦ k (ψ.symm.edgeEquiv ed)
  have hkT : ∀ ed, 0 < kT ed := fun ed ↦ hk (ψ.symm.edgeEquiv ed)
  have hu : tetrahedralRibbonGraph.IsUniformSubdivision (ratTetrahedralWeight r) kT := by
    rw [RibbonGraph.isUniformSubdivision_iff]
    refine ⟨hkT, 1 / (2 * (m : ℝ)), by positivity, fun ed ↦ ?_⟩
    have h1 := hψ' (ψ.symm.edgeEquiv ed)
    rw [PaperLib.RibbonGraph.Iso.edgeEquiv_symm, Equiv.apply_symm_apply] at h1
    rw [h1, hlen]; dsimp only [kT]; rw [PaperLib.RibbonGraph.Iso.edgeEquiv_symm]; ring
  have hlift : ((sphereCriticalGraph q).subdivide k hk).Iso
      (tetrahedralRibbonGraph.subdivide kT hkT) :=
    ψ.liftSubdivide hk hkT fun ed ↦ by
      simp only [kT, PaperLib.RibbonGraph.Iso.edgeEquiv_symm, Equiv.symm_apply_apply]
  have hbip : PaperLib.RibbonGraph.IsBipartite (tetrahedralRibbonGraph.subdivide kT hkT) :=
    (PaperLib.RibbonGraph.Iso.isBipartite_iff (φ.trans hlift)).mp
      (PaperLib.RibbonGraph.isBipartite_ofBipartite Γ)
  have hlb := min_edges_le_of_bipartite_uniformSubdivision hr_pos hr_sum hkT hu hbip
  have hdeg_eq : (tetrahedralRibbonGraph.subdivide kT hkT).edgeCount = degree P.β := by
    rw [← hcard, ← PaperLib.RibbonGraph.edgeCount_ofBipartite Γ]
    exact ((φ.trans hlift).edgeCount_eq).symm
  omega

/-- **Sharp Belyi degree realization (`2d` vs `4d`)**: for every positive rational triple
`r : Fin 3 → ℚ` (`r_0 + r_1 + r_2 = 1`) and every `IsUnitFourSimpleZeroStrebel q` whose critical
metric ribbon graph is metric-isomorphic to `(tetrahedralRibbonGraph, ratTetrahedralWeight r)`,
there exists an analytic Belyi pair `P` on `OnePoint ℂ` realizing the exact minimum degree
(`2d` if `Even d`, `4d` if `Odd d`) with
`P.strebelDifferential.MeromorphicEq (c • q.pullback e)`. -/
theorem exists_belyi_strebelDifferential_degree_eq_min
    {q : QuadraticDifferential (OnePoint ℂ)} (hq : IsUnitFourSimpleZeroStrebel q)
    {r : Fin 3 → ℚ} (hr_pos : ∀ i, 0 < r i) (hr_sum : r 0 + r 1 + r 2 = 1)
    (hiso : PaperLib.RibbonGraph.AreMetricIso (sphereCriticalGraph q) (sphereCriticalLength q)
      tetrahedralRibbonGraph (ratTetrahedralWeight r)) :
    ∃ (P : AnalyticBelyiPair.{0}) (e : P.X ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (c : ℂ),
      degree P.β = (if Even (ratOpenSimplex3Denom r) then 2 * ratOpenSimplex3Denom r
        else 4 * ratOpenSimplex3Denom r) ∧
      P.strebelDifferential.MeromorphicEq (c • q.pullback e) := by
  have ⟨S, hScard, hst, _⟩ := hq
  obtain ⟨ψ, hψ⟩ := (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mp hiso
  have hψ' := (PaperLib.RibbonGraph.Iso.isMetricIso_iff ψ _ _).mp hψ
  have hweight_eq : ∀ (kT : tetrahedralRibbonGraph.Edge → ℕ) (t m : ℕ),
      0 < t → (2 * m = t * ratOpenSimplex3Denom r) →
      (∀ d : Fin 12,
        kT (tetrahedralRibbonGraph.edgeOf d) = t * ratOpenSimplex3Num r (tetrahedralDartClass d)) →
      ∀ ed : tetrahedralRibbonGraph.Edge,
        ratTetrahedralWeight r ed = (kT ed : ℝ) / (2 * (m : ℝ)) := by
    intro kT t m ht_pos htm hkt ed
    obtain ⟨(d' : Fin 12), rfl⟩ := tetrahedralRibbonGraph.edgeOf_surjective ed
    have hqR : ((ratOpenSimplex3Num r (tetrahedralDartClass d') : ℕ) : ℝ) /
        (ratOpenSimplex3Denom r : ℝ) = (r (tetrahedralDartClass d') : ℝ) := by
      simpa using congrArg ((↑) : ℚ → ℝ)
        (ratOpenSimplex3Num_div_denom hr_pos (tetrahedralDartClass d'))
    have hvec : ∀ i : Fin 3,
        ![((r 0 : ℚ) : ℝ), ((r 1 : ℚ) : ℝ), ((r 2 : ℚ) : ℝ)] i = (r i : ℝ) := fun i ↦ by
      fin_cases i <;> rfl
    have htmR : (2 * (m : ℝ)) = (t : ℝ) * (ratOpenSimplex3Denom r : ℝ) := by exact_mod_cast htm
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
    have hd0 : (ratOpenSimplex3Denom r : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ratOpenSimplex3Denom_pos r).ne'
    rw [ratTetrahedralWeight_def, tetrahedralWeight_edgeOf, hvec, ← hqR, hkt d', htmR]
    push_cast; field_simp [ht0, hd0]
  have hrealize : ∃ (m : ℕ) (kT : tetrahedralRibbonGraph.Edge → ℕ) (hkT : ∀ ed, 0 < kT ed),
      0 < m ∧ (∀ ed, ratTetrahedralWeight r ed = (kT ed : ℝ) / (2 * (m : ℝ))) ∧
      PaperLib.RibbonGraph.IsBipartite (tetrahedralRibbonGraph.subdivide kT hkT) ∧
      (tetrahedralRibbonGraph.subdivide kT hkT).edgeCount =
        (if Even (ratOpenSimplex3Denom r) then 2 * ratOpenSimplex3Denom r
          else 4 * ratOpenSimplex3Denom r) := by
    have hnum_sum := ratOpenSimplex3Num_sum hr_pos hr_sum
    have hd_pos := ratOpenSimplex3Denom_pos r
    by_cases hd_ev : Even (ratOpenSimplex3Denom r)
    · obtain ⟨kT, hkT, hu, hbip, hec⟩ :=
        (exists_bipartite_uniformSubdivision_edges_eq_two_mul_iff hr_pos hr_sum).mpr hd_ev
      have ⟨m, hm_eq⟩ := hd_ev
      have hm_pos : 0 < m := by omega
      obtain ⟨t, ht_pos, hkt⟩ := (isUniformSubdivision_tetrahedral_iff hr_pos hr_sum kT).mp hu
      have ht1 : t = 1 := by
        have hsum_ed := edgeCount_subdivide_tetrahedral_of_class kT hkT
          (fun i ↦ t * ratOpenSimplex3Num r i) hkt
        nlinarith
      exact ⟨m, kT, hkT, hm_pos, hweight_eq kT t m ht_pos (by rw [ht1]; omega) hkt, hbip,
        by simp [hd_ev, hec]⟩
    · obtain ⟨kT, hkT, hu, hbip, hec⟩ :=
        exists_bipartite_uniformSubdivision_edges_eq_four_mul hr_pos hr_sum
      obtain ⟨t, ht_pos, hkt⟩ := (isUniformSubdivision_tetrahedral_iff hr_pos hr_sum kT).mp hu
      have ht2 : t = 2 := by
        have hsum_ed := edgeCount_subdivide_tetrahedral_of_class kT hkT
          (fun i ↦ t * ratOpenSimplex3Num r i) hkt
        nlinarith
      exact ⟨ratOpenSimplex3Denom r, kT, hkT, hd_pos,
        hweight_eq kT t (ratOpenSimplex3Denom r) ht_pos (by rw [ht2]) hkt, hbip,
        by simp [hd_ev, hec]⟩
  obtain ⟨m, kT, hkT, hm_pos, hlenT, hbipT, hecT⟩ := hrealize
  let k : (sphereCriticalGraph q).Edge → ℕ := fun ed ↦ kT (ψ.edgeEquiv ed)
  have hk : ∀ ed, 0 < k ed := fun ed ↦ hkT (ψ.edgeEquiv ed)
  have hlen : ∀ ed, sphereCriticalLength q ed = (k ed : ℝ) / (2 * (m : ℝ)) := fun ed ↦ by
    rw [← hψ' ed, hlenT]
  have hlift : ((sphereCriticalGraph q).subdivide k hk).Iso
      (tetrahedralRibbonGraph.subdivide kT hkT) :=
    ψ.liftSubdivide hk hkT fun _ ↦ rfl
  have hbip : PaperLib.RibbonGraph.IsBipartite ((sphereCriticalGraph q).subdivide k hk) :=
    (PaperLib.RibbonGraph.Iso.isBipartite_iff hlift).mpr hbipT
  obtain ⟨P, e, hdeg, hsmul⟩ :=
    exists_belyi_of_subdivision_isBipartite q S m k hk (by omega) hst hm_pos hlen hbip
  exact ⟨P, e, (m : ℂ) ^ 2, by rw [hdeg, hlift.edgeCount_eq, hecT], hsmul⟩

end Corollaries

/-! ### 3. Base-Case and Hypothesis-Sharpness Examples -/

section Examples

-- Symmetric four-banana ribbon graph with weights `(1/2, 1/2)` has unit face perimeters.
example :
    fourBananaRibbonGraph.IsConnected ∧ fourBananaRibbonGraph.genus = 0 ∧
      fourBananaRibbonGraph.faceCount = 4 ∧
      fourBananaRibbonGraph.IsMetric (fourBananaWeight (1 / 2) (1 / 2)) ∧
      ∀ f : fourBananaRibbonGraph.Face,
        fourBananaRibbonGraph.facePerimeterLinearMap (fourBananaWeight (1 / 2) (1 / 2)) f = 1 :=
  ⟨isConnected_fourBananaRibbonGraph, genus_fourBananaRibbonGraph, faceCount_fourBananaRibbonGraph,
    (isMetric_fourBananaWeight_iff (1 / 2) (1 / 2)).mpr ⟨by norm_num, by norm_num⟩,
    fun f ↦ by rw [facePerimeterLinearMap_fourBananaWeight]; norm_num⟩

-- Symmetric tetrahedral ribbon graph with weights `(1/3, 1/3, 1/3)` is trivalent with unit
-- face perimeters.
example :
    tetrahedralRibbonGraph.IsConnected ∧ tetrahedralRibbonGraph.genus = 0 ∧
      tetrahedralRibbonGraph.IsTrivalent ∧ tetrahedralRibbonGraph.faceCount = 4 ∧
      tetrahedralRibbonGraph.IsMetric (tetrahedralWeight (1 / 3) (1 / 3) (1 / 3)) ∧
      ∀ f : tetrahedralRibbonGraph.Face,
        tetrahedralRibbonGraph.facePerimeterLinearMap
          (tetrahedralWeight (1 / 3) (1 / 3) (1 / 3)) f = 1 :=
  ⟨isConnected_tetrahedralRibbonGraph, genus_tetrahedralRibbonGraph,
    isTrivalent_tetrahedralRibbonGraph, faceCount_tetrahedralRibbonGraph,
    (isMetric_tetrahedralWeight_iff (1 / 3) (1 / 3) (1 / 3)).mpr
      ⟨by norm_num, by norm_num, by norm_num⟩,
    fun f ↦ by rw [facePerimeterLinearMap_tetrahedralWeight]; norm_num⟩

-- Even-denominator rational triple `r = (1/4, 1/4, 1/2)` admits an `8`-edge bipartite
-- uniform subdivision.
example :
    let r : Fin 3 → ℚ := ![1 / 4, 1 / 4, 1 / 2]
    ∃ (k : tetrahedralRibbonGraph.Edge → ℕ) (hk : ∀ e, 0 < k e),
      tetrahedralRibbonGraph.IsUniformSubdivision (ratTetrahedralWeight r) k ∧
      PaperLib.RibbonGraph.IsBipartite (tetrahedralRibbonGraph.subdivide k hk) ∧
      (tetrahedralRibbonGraph.subdivide k hk).edgeCount = 8 := by
  intro r
  have hr_pos : ∀ i : Fin 3, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hr_sum : r 0 + r 1 + r 2 = 1 := by norm_num [r]
  have hd : ratOpenSimplex3Denom r = 4 := by rw [ratOpenSimplex3Denom_def]; norm_num [r]
  obtain ⟨k, hk, hu, hbip, hec⟩ :=
    (exists_bipartite_uniformSubdivision_edges_eq_two_mul_iff hr_pos hr_sum).mpr
      (by rw [hd]; exact ⟨2, rfl⟩)
  exact ⟨k, hk, hu, hbip, by rw [hec, hd]⟩

-- Odd-denominator rational triple `r = (1/3, 1/3, 1/3)` admits a `12`-edge bipartite
-- uniform subdivision.
example :
    let r : Fin 3 → ℚ := ![1 / 3, 1 / 3, 1 / 3]
    ∃ (k : tetrahedralRibbonGraph.Edge → ℕ) (hk : ∀ e, 0 < k e),
      tetrahedralRibbonGraph.IsUniformSubdivision (ratTetrahedralWeight r) k ∧
      PaperLib.RibbonGraph.IsBipartite (tetrahedralRibbonGraph.subdivide k hk) ∧
      (tetrahedralRibbonGraph.subdivide k hk).edgeCount = 12 := by
  intro r
  have hr_pos : ∀ i : Fin 3, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hr_sum : r 0 + r 1 + r 2 = 1 := by norm_num [r]
  have hd : ratOpenSimplex3Denom r = 3 := by rw [ratOpenSimplex3Denom_def]; norm_num [r]
  obtain ⟨k, hk, hu, hbip, hec⟩ :=
    exists_bipartite_uniformSubdivision_edges_eq_four_mul hr_pos hr_sum
  exact ⟨k, hk, hu, hbip, by rw [hec, hd]⟩

-- Parity sharpness: `r = (1/3, 1/3, 1/3)` (`d = 3`) admits no `6`-edge bipartite uniform
-- subdivision.
example :
    let r : Fin 3 → ℚ := ![1 / 3, 1 / 3, 1 / 3]
    ¬ ∃ (k : tetrahedralRibbonGraph.Edge → ℕ) (hk : ∀ e, 0 < k e),
        tetrahedralRibbonGraph.IsUniformSubdivision (ratTetrahedralWeight r) k ∧
        PaperLib.RibbonGraph.IsBipartite (tetrahedralRibbonGraph.subdivide k hk) ∧
        (tetrahedralRibbonGraph.subdivide k hk).edgeCount = 6 := by
  intro r h
  have hr_pos : ∀ i : Fin 3, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hr_sum : r 0 + r 1 + r 2 = 1 := by norm_num [r]
  have hd : ratOpenSimplex3Denom r = 3 := by rw [ratOpenSimplex3Denom_def]; norm_num [r]
  have hev : Even (ratOpenSimplex3Denom r) :=
    (exists_bipartite_uniformSubdivision_edges_eq_two_mul_iff hr_pos hr_sum).mp (by
      simpa [hd] using h)
  rw [hd] at hev
  obtain ⟨s, hs⟩ := hev; omega

-- Vertex-degree sharpness: relaxing minimum degree `≥ 3` to `2` admits a connected genus-`0`
-- planar ribbon graph with a `1`-gon face.
example :
    ∃ (G : RibbonGraph.{0}),
      G.IsConnected ∧ G.genus = 0 ∧ ¬ G.HasMinVertexDegreeThree ∧
        ∃ f : G.Face, G.faceDegree f = 1 := by
  let G : RibbonGraph.{0} :=
    { D := Fin 2
      fintypeD := inferInstance
      decidableEqD := inferInstance
      rot := Equiv.swap (0 : Fin 2) 1
      edgeRev := Equiv.swap (0 : Fin 2) 1
      isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide }
  have hV : G.vertexCount = 1 := by rw [G.vertexCount_def]; decide
  have hE : G.edgeCount = 1 := by rw [G.edgeCount_def]; decide
  have hF : G.faceCount = 2 := by rw [G.faceCount_def]; decide
  have hgen : G.genus = 0 := by
    rw [G.genus_def, G.eulerChar_def, hV, hE, hF]; rfl
  have hconn : G.IsConnected := by
    rw [G.isConnected_iff]
    refine ⟨⟨(0 : Fin 2)⟩, ⟨fun a b ↦ ?_⟩⟩
    have hρ : G.rot ∈ G.monodromyGroup := G.rot_mem_monodromyGroup
    fin_cases a <;> fin_cases b
    · exact ⟨⟨1, one_mem _⟩, rfl⟩
    · exact ⟨⟨G.rot, hρ⟩, by change G.rot 0 = 1; rfl⟩
    · exact ⟨⟨G.rot, hρ⟩, by change G.rot 1 = 0; rfl⟩
    · exact ⟨⟨1, one_mem _⟩, rfl⟩
  have hdeg0 : G.vertexDegree (G.vertexOf (0 : Fin 2)) = 2 := by
    rw [G.vertexDegree_def, ← Fintype.card_subtype]
    let ρ : Equiv.Perm (Fin 2) := G.rot
    have hc : @Fintype.card {x : Fin 2 // ρ.SameCycle x (0 : Fin 2)}
        (Subtype.fintype _) = 2 := by decide
    refine Eq.trans ?_ hc
    exact @Fintype.card_congr _ _ _ (Subtype.fintype _)
      (Equiv.subtypeEquivRight fun x ↦ G.vertexOf_eq_vertexOf_iff)
  have hnot3 : ¬ G.HasMinVertexDegreeThree := fun h ↦ by
    have := (G.hasMinVertexDegreeThree_iff.mp h) (G.vertexOf (0 : Fin 2)); omega
  have hf0 : G.faceDegree (G.faceOf (0 : Fin 2)) = 1 := by
    rw [G.faceDegree_def, ← Fintype.card_subtype]
    let φ : Equiv.Perm (Fin 2) := G.facePerm
    have hc : @Fintype.card {x : Fin 2 // φ.SameCycle x (0 : Fin 2)}
        (Subtype.fintype _) = 1 := by decide
    refine Eq.trans ?_ hc
    exact @Fintype.card_congr _ _ _ (Subtype.fintype _)
      (Equiv.subtypeEquivRight fun x ↦ G.faceOf_eq_faceOf_iff)
  exact ⟨G, hconn, hgen, hnot3, G.faceOf (0 : Fin 2), hf0⟩

end Examples

end PaperLib.Geometry.StrebelDessinModuli
