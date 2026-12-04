module

public import PaperLib.Geometry.StrebelDessinModuli.GluedStrebel
public import PaperLib.Geometry.StrebelDessinModuli.HarmonicDipole

import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Cellular `H¹ = 0` in Genus `0`, Strip Primitives, and Dipole Face Transfer

Analytic and cohomological primitives supporting genus-`0` uniformization of glued Strebel
surfaces:

1. **Cellular cohomology vanishing (`exists_vertexPotential_of_faceCoboundary_eq_zero`):**
   For any connected genus-`0` ribbon graph `M` and edge section `s`, rank-nullity combined with
   `Matrix.rank_transpose` and Euler characteristic `V - E + F = 2` shows `range d⁰ = ker d¹` over
   `ℂ`.
2. **Holomorphic primitives on vertical strips (`exists_primitive_on_strip`):**
   Via the explicit biholomorphism `stripToBall` between `{ζ : ℂ | 0 < ζ.re ∧ ζ.re < w}` and the
   unit disk `ball (0 : ℂ) 1`.
3. **Dipole principal-part transfer (`exists_dipole_facePrimitive`):**
   Transfers a zero-residue double-pole meromorphic `1`-form from `chartAt ℂ (polePoint D f₀)` into
   the canonical face chart `gluedChart D (.face f₀)` using iterated `dslope`, producing a local
   primitive `w ↦ c₁⁻¹ * w⁻¹ + G₀ w` with `c₁ ≠ 0` and `G₀` analytic on `ball (0 : ℂ) 1`.

## Main declarations

* `TauCeti.RiemannSurface.ribbonEdgeSign`
* `TauCeti.RiemannSurface.exists_vertexPotential_of_faceCoboundary_eq_zero`
* `TauCeti.RiemannSurface.exists_primitive_on_strip`
* `TauCeti.RiemannSurface.eq_const_on_convex`
* `TauCeti.RiemannSurface.hasDerivAt_primitive_comp`
* `TauCeti.RiemannSurface.exists_dipole_facePrimitive`
-/

public noncomputable section

open scoped ContDiff Manifold Matrix
open Complex Filter IsManifold Metric Set Topology

namespace TauCeti.RiemannSurface

/-! ### 1. Cellular Cohomology Vanishing in Genus `0` -/

section CellularCohomology

/-- Orientation sign `+1` or `-1` of a dart `d` relative to an edge section `s : M.Edge → M.D`. -/
def ribbonEdgeSign (M : PaperLib.RibbonGraph.{0}) (s : M.Edge → M.D) (d : M.D) : ℂ :=
  if d = s (M.edgeOf d) then 1 else -1

/-- `ribbonEdgeSign` evaluates to `1` on darts matching the chosen edge section. -/
theorem ribbonEdgeSign_of_eq {M : PaperLib.RibbonGraph.{0}} {s : M.Edge → M.D} {d : M.D}
    (h : d = s (M.edgeOf d)) : ribbonEdgeSign M s d = 1 := by
  classical exact ite_eq_left h

/-- `ribbonEdgeSign` evaluates to `1` on section values `s e`. -/
@[simp]
theorem ribbonEdgeSign_self {M : PaperLib.RibbonGraph.{0}} {s : M.Edge → M.D}
    (hs : ∀ e, M.edgeOf (s e) = e) (e : M.Edge) : ribbonEdgeSign M s (s e) = 1 :=
  ribbonEdgeSign_of_eq (by rw [hs e])

/-- `ribbonEdgeSign` evaluates to `-1` on darts opposite the chosen edge section. -/
theorem ribbonEdgeSign_of_ne {M : PaperLib.RibbonGraph.{0}} {s : M.Edge → M.D} {d : M.D}
    (h : d ≠ s (M.edgeOf d)) : ribbonEdgeSign M s d = -1 := by
  classical exact ite_eq_right h

/-- Reversing a dart negates `ribbonEdgeSign`. -/
theorem ribbonEdgeSign_edgeRev {M : PaperLib.RibbonGraph.{0}} {s : M.Edge → M.D}
    (hs : ∀ e, M.edgeOf (s e) = e) (d : M.D) :
    ribbonEdgeSign M s (M.edgeRev d) = -ribbonEdgeSign M s d := by
  rcases M.edgeOf_eq_edgeOf_iff.mp (hs (M.edgeOf d)).symm with h | h
  · have hne : M.edgeRev d ≠ s (M.edgeOf (M.edgeRev d)) := by
      rw [M.edgeOf_edgeRev, ← h]; exact M.edgeRev_ne d
    rw [ribbonEdgeSign_of_ne hne, ribbonEdgeSign_of_eq h]
  · have hne : d ≠ s (M.edgeOf d) := fun heq ↦ M.edgeRev_ne _ (h.symm.trans heq)
    have hrev : M.edgeRev d = s (M.edgeOf (M.edgeRev d)) := by
      rw [M.edgeOf_edgeRev]
      calc M.edgeRev d = M.edgeRev (M.edgeRev (s (M.edgeOf d))) := congrArg M.edgeRev h
        _ = s (M.edgeOf d) := M.edgeRev_apply_apply _
    rw [ribbonEdgeSign_of_eq hrev, ribbonEdgeSign_of_ne hne, neg_neg]

private theorem ribbonEdgeSign_mul_vertexDiff {M : PaperLib.RibbonGraph.{0}} {s : M.Edge → M.D}
    (hs : ∀ e, M.edgeOf (s e) = e) (a : M.Vertex → ℂ) (d : M.D) :
    ribbonEdgeSign M s d *
        (a (M.vertexOf (M.edgeRev (s (M.edgeOf d)))) - a (M.vertexOf (s (M.edgeOf d)))) =
      a (M.vertexOf (M.facePerm d)) - a (M.vertexOf d) := by
  have hvp : M.vertexOf (M.facePerm d) = M.vertexOf (M.edgeRev d) := by
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
    have h1 := M.vertexOf_rot (M.rot⁻¹ (M.edgeRev d))
    simpa using h1.symm
  rw [hvp]
  rcases M.edgeOf_eq_edgeOf_iff.mp (hs (M.edgeOf d)).symm with h | h
  · rw [ribbonEdgeSign_of_eq h, one_mul, ← h]
  · have hne : d ≠ s (M.edgeOf d) := fun heq ↦ M.edgeRev_ne _ (h.symm.trans heq)
    have hrev : M.edgeRev d = s (M.edgeOf d) := by
      calc M.edgeRev d = M.edgeRev (M.edgeRev (s (M.edgeOf d))) := congrArg M.edgeRev h
        _ = s (M.edgeOf d) := M.edgeRev_apply_apply _
    rw [ribbonEdgeSign_of_ne hne, ← hrev, M.edgeRev_apply_apply]
    ring

private theorem eq_const_of_monodromy_inv {M : PaperLib.RibbonGraph.{0}} (hconn : M.IsConnected)
    {φ : M.D → ℂ} (hrot : ∀ d, φ (M.rot d) = φ d) (hrev : ∀ d, φ (M.edgeRev d) = φ d) :
    ∃ c : ℂ, ∀ d, φ d = c := by
  obtain ⟨⟨d₀⟩, htrans⟩ := M.isConnected_iff.mp hconn
  refine ⟨φ d₀, fun d ↦ ?_⟩
  obtain ⟨g, rfl⟩ := htrans.exists_smul_eq d₀ d
  have hinv : ∀ h ∈ M.monodromyGroup, ∀ x : M.D, φ (h x) = φ x := by
    intro h hh
    rw [M.monodromyGroup_def] at hh
    refine Subgroup.closure_induction
      (p := fun k _ ↦ ∀ x : M.D, φ (k x) = φ x) ?_ ?_ ?_ ?_ hh
    · intro k hk x
      rcases Set.mem_insert_iff.mp hk with rfl | hk'
      · exact hrot x
      · rw [Set.mem_singleton_iff.mp hk']; exact hrev x
    · intro x; rfl
    · intro k₁ k₂ _ _ ih₁ ih₂ x; exact (ih₁ (k₂ x)).trans (ih₂ x)
    · intro k _ ih x
      have h1 := ih (k⁻¹ x)
      simpa using h1.symm
  exact hinv g.1 g.2 d₀

private theorem finrank_constSubmodule {ι : Type*} [Nonempty ι] :
    Module.finrank ℂ (Submodule.span ℂ ({fun _ : ι ↦ (1 : ℂ)} : Set (ι → ℂ))) = 1 := by
  have hne : (fun _ : ι ↦ (1 : ℂ)) ≠ 0 := by
    intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have := congrFun h i₀
    norm_num at this
  exact finrank_span_singleton hne

/-- **Vanishing of cellular `H¹(M; ℂ)` in genus `0`.**
For any connected genus-`0` ribbon graph `M` and edge section `s`, every edge `1`-cochain whose
signed sum around every face boundary vanishes is the coboundary of a vertex `0`-cochain. -/
theorem exists_vertexPotential_of_faceCoboundary_eq_zero
    {M : PaperLib.RibbonGraph.{0}} (hconn : M.IsConnected) (hgenus : M.genus = 0)
    (s : M.Edge → M.D) (hs : ∀ e, M.edgeOf (s e) = e)
    (b : M.Edge → ℂ)
    (hb : ∀ f : M.Face,
      ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f),
        ribbonEdgeSign M s d * b (M.edgeOf d) = 0) :
    ∃ a : M.Vertex → ℂ, ∀ e : M.Edge,
      b e = a (M.vertexOf (M.edgeRev (s e))) - a (M.vertexOf (s e)) := by
  classical
  obtain ⟨⟨d₀⟩, _⟩ := M.isConnected_iff.mp hconn
  let _ : Nonempty M.Vertex := ⟨M.vertexOf d₀⟩
  let _ : Nonempty M.Face := ⟨M.faceOf d₀⟩
  let d0 : (M.Vertex → ℂ) →ₗ[ℂ] (M.Edge → ℂ) :=
    { toFun := fun a e ↦ a (M.vertexOf (M.edgeRev (s e))) - a (M.vertexOf (s e))
      map_add' := fun a₁ a₂ ↦ by funext e; simp; ring
      map_smul' := fun c a ↦ by funext e; simp; ring }
  let A : Matrix M.Face M.Edge ℂ :=
    Matrix.of fun f e ↦
      ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f ∧ M.edgeOf d = e),
        ribbonEdgeSign M s d
  have hA_mulVec (u : M.Edge → ℂ) (f : M.Face) :
      A.mulVec u f =
        ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f),
          ribbonEdgeSign M s d * u (M.edgeOf d) := by
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Finset.sum_mul]
    rw [← Finset.sum_sigma (s := (Finset.univ : Finset M.Edge))
      (t := fun e ↦ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f ∧ M.edgeOf d = e))
      (f := fun p ↦ ribbonEdgeSign M s p.2 * u p.1)]
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
    · rintro ⟨e, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      exact hp.1
    · rintro ⟨e₁, d₁⟩ hp₁ ⟨e₂, d₂⟩ hp₂ hEq
      dsimp only at hEq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp₁ hp₂
      have he : e₁ = e₂ := by rw [← hp₁.2, hEq, hp₂.2]
      subst he; subst hEq; rfl
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨⟨M.edgeOf d, d⟩, ?_, rfl⟩
      simp [hd]
    · rintro ⟨e, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      rw [hp.2]
  have hAT_mulVec (c : M.Face → ℂ) (e : M.Edge) :
      Aᵀ.mulVec c e = c (M.faceOf (s e)) - c (M.faceOf (M.edgeRev (s e))) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply,
      Finset.sum_mul]
    rw [← Finset.sum_sigma (s := (Finset.univ : Finset M.Face))
      (t := fun f ↦ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f ∧ M.edgeOf d = e))
      (f := fun p ↦ ribbonEdgeSign M s p.2 * c p.1)]
    have hsum :
        ∑ p ∈ (Finset.univ : Finset M.Face).sigma
            (fun f ↦ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f ∧ M.edgeOf d = e)),
          ribbonEdgeSign M s p.2 * c p.1 =
        ∑ d ∈ ({s e, M.edgeRev (s e)} : Finset M.D), ribbonEdgeSign M s d * c (M.faceOf d) := by
      refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
      · rintro ⟨f, d⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        have hEq : M.edgeOf d = M.edgeOf (s e) := hp.2.trans (hs e).symm
        rcases M.edgeOf_eq_edgeOf_iff.mp hEq with h | h <;> simp [h]
      · rintro ⟨f₁, d₁⟩ hp₁ ⟨f₂, d₂⟩ hp₂ hEq
        dsimp only at hEq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp₁ hp₂
        have hf : f₁ = f₂ := by rw [← hp₁.1, hEq, hp₂.1]
        subst hf; subst hEq; rfl
      · intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        have he : M.edgeOf d = e := by
          rcases hd with rfl | rfl
          · exact hs e
          · rw [M.edgeOf_edgeRev, hs e]
        exact ⟨⟨M.faceOf d, d⟩, by simp [he], rfl⟩
      · rintro ⟨f, d⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        rw [hp.1]
    rw [hsum, Finset.sum_pair (M.edgeRev_ne (s e)).symm]
    have hs1 : ribbonEdgeSign M s (s e) = 1 := ribbonEdgeSign_of_eq (by rw [hs e])
    have hs2 : ribbonEdgeSign M s (M.edgeRev (s e)) = -1 := by
      rw [ribbonEdgeSign_edgeRev hs, hs1]
    rw [hs1, hs2]
    ring
  have hle : LinearMap.range d0 ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker]
    funext f
    change A.mulVec (d0 a) f = 0
    rw [hA_mulVec]
    have hterm : ∀ d : M.D, ribbonEdgeSign M s d * (d0 a) (M.edgeOf d) =
        a (M.vertexOf (M.facePerm d)) - a (M.vertexOf d) := fun d ↦
      ribbonEdgeSign_mul_vertexDiff hs a d
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hperm :
        ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f), a (M.vertexOf (M.facePerm d)) =
        ∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f), a (M.vertexOf d) := by
      refine Finset.sum_bij (fun d _ ↦ M.facePerm d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        rwa [M.faceOf_facePerm]
      · intro _ _ _ _ h; exact M.facePerm.injective h
      · intro d hd
        refine ⟨M.facePerm⁻¹ d, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        rw [← M.faceOf_facePerm (M.facePerm⁻¹ d)]; simpa using hd
    rw [hperm, sub_self]
  have hker_d0 : LinearMap.ker d0 =
      Submodule.span ℂ ({fun _ : M.Vertex ↦ (1 : ℂ)} : Set (M.Vertex → ℂ)) := by
    refine le_antisymm ?_ ?_
    · intro a ha
      rw [LinearMap.mem_ker] at ha
      have hrev : ∀ d : M.D, a (M.vertexOf (M.edgeRev d)) = a (M.vertexOf d) := by
        intro d
        have h0 := congrFun ha (M.edgeOf d)
        change a (M.vertexOf (M.edgeRev (s (M.edgeOf d)))) - a (M.vertexOf (s (M.edgeOf d))) = 0
          at h0
        have heq := sub_eq_zero.mp h0
        rcases M.edgeOf_eq_edgeOf_iff.mp (hs (M.edgeOf d)).symm with h | h
        · rwa [h]
        · rw [h, M.edgeRev_apply_apply]; exact heq.symm
      obtain ⟨c, hc⟩ := eq_const_of_monodromy_inv hconn (φ := fun d ↦ a (M.vertexOf d))
        (fun d ↦ congrArg a (M.vertexOf_rot d)) hrev
      have ha_eq : a = c • (fun _ : M.Vertex ↦ (1 : ℂ)) := by
        funext v
        obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
        simpa using hc d
      rw [ha_eq]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      funext e
      change (1 : ℂ) - 1 = 0
      ring
  have hker_AT : LinearMap.ker Aᵀ.mulVecLin =
      Submodule.span ℂ ({fun _ : M.Face ↦ (1 : ℂ)} : Set (M.Face → ℂ)) := by
    refine le_antisymm ?_ ?_
    · intro c hc
      rw [LinearMap.mem_ker] at hc
      have hrev : ∀ d : M.D, c (M.faceOf (M.edgeRev d)) = c (M.faceOf d) := by
        intro d
        have h0 := congrFun hc (M.edgeOf d)
        change Aᵀ.mulVec c (M.edgeOf d) = 0 at h0
        rw [hAT_mulVec] at h0
        have heq := sub_eq_zero.mp h0
        rcases M.edgeOf_eq_edgeOf_iff.mp (hs (M.edgeOf d)).symm with h | h
        · rw [h]; exact heq.symm
        · rwa [h, M.edgeRev_apply_apply]
      have hrot : ∀ d : M.D, c (M.faceOf (M.rot d)) = c (M.faceOf d) := by
        intro d
        have h1 : M.facePerm (M.edgeRev (M.rot d)) = d := by
          rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, M.edgeRev_apply_apply]
          exact Equiv.symm_apply_apply M.rot d
        have h2 := M.faceOf_facePerm (M.edgeRev (M.rot d))
        rw [h1] at h2
        rw [← hrev (M.rot d), ← h2]
      obtain ⟨k, hk⟩ := eq_const_of_monodromy_inv hconn (φ := fun d ↦ c (M.faceOf d)) hrot hrev
      have hc_eq : c = k • (fun _ : M.Face ↦ (1 : ℂ)) := by
        funext f
        obtain ⟨d, rfl⟩ := M.faceOf_surjective f
        simpa using hk d
      rw [hc_eq]
      exact Submodule.smul_mem _ k (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      funext e
      change Aᵀ.mulVec (fun _ ↦ 1) e = 0
      rw [hAT_mulVec]
      ring
  have hdim_d0 : Module.finrank ℂ (LinearMap.range d0) + 1 = M.vertexCount := by
    have hrn := LinearMap.finrank_range_add_finrank_ker d0
    rw [hker_d0, finrank_constSubmodule, Module.finrank_pi, ← M.vertexCount_def] at hrn
    exact hrn
  have hdim_AT : Aᵀ.rank + 1 = M.faceCount := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
    rw [hker_AT, finrank_constSubmodule, Module.finrank_pi, ← M.faceCount_def] at hrn
    exact hrn
  have hdim_A : A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) = M.edgeCount := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi, ← M.edgeCount_def] at hrn
    exact hrn
  have heuler : (M.vertexCount : ℤ) - M.edgeCount + M.faceCount = 2 := by
    have h := hconn.two_sub_two_mul_genus
    rw [hgenus, M.eulerChar_def] at h
    omega
  have hrank_eq : Module.finrank ℂ (LinearMap.range d0) =
      Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
    have htr : Aᵀ.rank = A.rank := Matrix.rank_transpose A
    omega
  have hEq_sub : LinearMap.range d0 = LinearMap.ker A.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle hrank_eq
  have hb_ker : b ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker]
    funext f
    change A.mulVec b f = 0
    rw [hA_mulVec]
    exact hb f
  rw [← hEq_sub] at hb_ker
  obtain ⟨a, ha⟩ := hb_ker
  exact ⟨a, fun e ↦ (congrFun ha e).symm⟩

end CellularCohomology

/-! ### 2. Strip Primitives, Convex Constancy, and Dipole Face Transfer -/

section ComplexHelpers

private def openStrip (w : ℝ) : Set ℂ :=
  {ζ : ℂ | 0 < ζ.re ∧ ζ.re < w}

private theorem isOpen_openStrip (w : ℝ) : IsOpen (openStrip w) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

private def stripToBall (w : ℝ) (ζ : ℂ) : ℂ :=
  (Complex.exp (Complex.I * ((Real.pi / w : ℝ) : ℂ) * ζ) - Complex.I) /
    (Complex.exp (Complex.I * ((Real.pi / w : ℝ) : ℂ) * ζ) + Complex.I)

private def ballToStrip (w : ℝ) (z : ℂ) : ℂ :=
  ((w / Real.pi : ℝ) : ℂ) * (-Complex.I) * Complex.log (Complex.I * ((1 + z) / (1 - z)))

private theorem stripExp_im_pos {w : ℝ} (hw : 0 < w) {ζ : ℂ} (hζ : ζ ∈ openStrip w) :
    0 < (Complex.exp (Complex.I * ((Real.pi / w : ℝ) : ℂ) * ζ)).im := by
  rw [Complex.exp_im]
  have him : (Complex.I * ((Real.pi / w : ℝ) : ℂ) * ζ).im = (Real.pi / w) * ζ.re := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [him]
  refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
  · exact mul_pos (div_pos Real.pi_pos hw) hζ.1
  · calc (Real.pi / w) * ζ.re < (Real.pi / w) * w :=
          mul_lt_mul_of_pos_left hζ.2 (div_pos Real.pi_pos hw)
      _ = Real.pi := div_mul_cancel₀ Real.pi hw.ne'

private theorem stripToBall_mem_ball {w : ℝ} (hw : 0 < w) {ζ : ℂ} (hζ : ζ ∈ openStrip w) :
    stripToBall w ζ ∈ ball (0 : ℂ) 1 := by
  set u := Complex.exp (Complex.I * ((Real.pi / w : ℝ) : ℂ) * ζ)
  have hu_im : 0 < u.im := stripExp_im_pos hw hζ
  have hden_ne : u + Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
    linarith
  rw [mem_ball_zero_iff, stripToBall, norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
  have hsq : ‖u - Complex.I‖ ^ 2 < ‖u + Complex.I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, sub_zero, add_zero]
    nlinarith
  nlinarith [norm_nonneg (u - Complex.I), norm_nonneg (u + Complex.I)]

private theorem cayley_im_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (Complex.I * ((1 + z) / (1 - z))).im := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hz1; exact lt_irrefl 1 hz1
  have hnsq_pos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr h1z
  have hre : ((1 + z) / (1 - z)).re = (1 - Complex.normSq z) / Complex.normSq (1 - z) := by
    rw [Complex.div_re, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, zero_add, zero_sub]
    ring
  have hnsq_lt : Complex.normSq z < 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg z]
  simpa [Complex.mul_im, hre] using div_pos (sub_pos.mpr hnsq_lt) hnsq_pos

private theorem arg_pos_of_im_pos {u : ℂ} (hu : 0 < u.im) : 0 < Complex.arg u := by
  have hne : u ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hu; exact lt_irrefl 0 hu
  have hsin_pos : 0 < Real.sin (Complex.arg u) := by
    rw [Complex.sin_arg]
    exact div_pos hu (norm_pos_iff.mpr hne)
  by_contra hle
  push Not at hle
  have hgt : -Real.pi < Complex.arg u := Complex.neg_pi_lt_arg u
  have hnonpos : Real.sin (Complex.arg u) ≤ 0 := by
    have hsin_neg : 0 ≤ Real.sin (-Complex.arg u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hsin_neg
    linarith
  linarith

private theorem ballToStrip_mem_openStrip {w : ℝ} (hw : 0 < w) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ballToStrip w z ∈ openStrip w := by
  set u := Complex.I * ((1 + z) / (1 - z))
  have hu_im : 0 < u.im := cayley_im_pos hz
  have harg_pos : 0 < Complex.arg u := arg_pos_of_im_pos hu_im
  have harg_lt : Complex.arg u < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi u) fun h ↦ by
      have him := (Complex.arg_eq_pi_iff.mp h).2
      linarith
  have hre : (ballToStrip w z).re = (w / Real.pi) * Complex.arg u := by
    simp only [ballToStrip, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
    ring
  refine ⟨?_, ?_⟩
  · rw [hre]; exact mul_pos (div_pos hw Real.pi_pos) harg_pos
  · rw [hre]
    calc (w / Real.pi) * Complex.arg u < (w / Real.pi) * Real.pi :=
          mul_lt_mul_of_pos_left harg_lt (div_pos hw Real.pi_pos)
      _ = w := div_mul_cancel₀ w Real.pi_pos.ne'

private theorem ballToStrip_stripToBall {w : ℝ} (hw : 0 < w) {ζ : ℂ} (hζ : ζ ∈ openStrip w) :
    ballToStrip w (stripToBall w ζ) = ζ := by
  set s := Complex.I * ((Real.pi / w : ℝ) : ℂ) * ζ
  set u := Complex.exp s
  have hu_im : 0 < u.im := stripExp_im_pos hw hζ
  have hden_ne : u + Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
    linarith
  have h1m : 1 - (u - Complex.I) / (u + Complex.I) = 2 * Complex.I / (u + Complex.I) := by
    field_simp [hden_ne]; ring
  have h1p : 1 + (u - Complex.I) / (u + Complex.I) = 2 * u / (u + Complex.I) := by
    field_simp [hden_ne]; ring
  have hcay : Complex.I * ((1 + stripToBall w ζ) / (1 - stripToBall w ζ)) = u := by
    dsimp only [stripToBall]
    rw [h1p, h1m]
    field_simp [hden_ne, Complex.I_ne_zero]
  have hs_im : s.im = (Real.pi / w) * ζ.re := by
    simp [s, Complex.mul_re, Complex.mul_im]
  have hs_gt : -Real.pi < s.im := by
    rw [hs_im]
    linarith [mul_pos (div_pos Real.pi_pos hw) hζ.1, Real.pi_pos]
  have hs_le : s.im ≤ Real.pi := by
    rw [hs_im]
    have hlt : (Real.pi / w) * ζ.re < Real.pi := by
      calc (Real.pi / w) * ζ.re < (Real.pi / w) * w :=
            mul_lt_mul_of_pos_left hζ.2 (div_pos Real.pi_pos hw)
        _ = Real.pi := div_mul_cancel₀ Real.pi hw.ne'
    exact hlt.le
  rw [ballToStrip, hcay, Complex.log_exp hs_gt hs_le]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  dsimp only [s]
  push_cast
  have hI2 : (-Complex.I) * Complex.I = (1 : ℂ) := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  calc ((w : ℂ) / (Real.pi : ℂ)) * (-Complex.I) * (Complex.I * ((Real.pi : ℂ) / (w : ℂ)) * ζ)
      = (((w : ℂ) / (Real.pi : ℂ)) * ((Real.pi : ℂ) / (w : ℂ))) * ((-Complex.I) * Complex.I) * ζ :=
        by ring
    _ = 1 * 1 * ζ := by rw [hI2]; field_simp [hpi_ne, hw_ne]
    _ = ζ := by ring

private theorem differentiableOn_stripToBall {w : ℝ} (hw : 0 < w) :
    DifferentiableOn ℂ (stripToBall w) (openStrip w) := by
  intro ζ hζ
  have hden_ne : Complex.exp (Complex.I * ((Real.pi / w : ℝ) : ℂ) * ζ) + Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
    linarith [stripExp_im_pos hw hζ]
  have hexp : DifferentiableAt ℂ
      (fun u : ℂ ↦ Complex.exp (Complex.I * ((Real.pi / w : ℝ) : ℂ) * u)) ζ :=
    ((differentiableAt_const _).mul differentiableAt_id).cexp
  exact ((hexp.sub (differentiableAt_const _)).div
    (hexp.add (differentiableAt_const _)) hden_ne).differentiableWithinAt

private theorem differentiableOn_ballToStrip {w : ℝ} :
    DifferentiableOn ℂ (ballToStrip w) (ball (0 : ℂ) 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hz1; exact lt_irrefl 1 hz1
  have hcay_diff : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.I * ((1 + u) / (1 - u))) z :=
    (differentiableAt_const _).mul
      (((differentiableAt_const _).add differentiableAt_id).div
        ((differentiableAt_const _).sub differentiableAt_id) h1z)
  have hslit : Complex.I * ((1 + z) / (1 - z)) ∈ Complex.slitPlane :=
    Or.inr (cayley_im_pos hz).ne'
  have hlog : DifferentiableAt ℂ
      (fun u : ℂ ↦ Complex.log (Complex.I * ((1 + u) / (1 - u)))) z := by
    change DifferentiableAt ℂ (Complex.log ∘ fun u : ℂ ↦ Complex.I * ((1 + u) / (1 - u))) z
    exact (Complex.hasDerivAt_log hslit).differentiableAt.comp z hcay_diff
  exact ((differentiableAt_const _).mul hlog).differentiableWithinAt

/-- Every holomorphic function on the open vertical strip `{ζ : ℂ | 0 < ζ.re ∧ ζ.re < w}` admits a
global holomorphic primitive there. -/
theorem exists_primitive_on_strip {w : ℝ} (hw : 0 < w) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {ζ : ℂ | 0 < ζ.re ∧ ζ.re < w}) :
    ∃ P : ℂ → ℂ, ∀ ζ, 0 < ζ.re → ζ.re < w → HasDerivAt P (h ζ) ζ := by
  let g : ℂ → ℂ := fun z ↦ h (ballToStrip w z) * deriv (ballToStrip w) z
  have hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := by
    have hcomp : DifferentiableOn ℂ (h ∘ ballToStrip w) (ball (0 : ℂ) 1) :=
      hh.comp differentiableOn_ballToStrip fun z hz ↦ ballToStrip_mem_openStrip hw hz
    have hder : DifferentiableOn ℂ (deriv (ballToStrip w)) (ball (0 : ℂ) 1) :=
      differentiableOn_ballToStrip.deriv isOpen_ball
    exact hcomp.mul hder
  obtain ⟨Q, hQ⟩ := hg.isExactOn_ball
  refine ⟨Q ∘ stripToBall w, fun ζ hre1 hre2 ↦ ?_⟩
  have hζ : ζ ∈ openStrip w := ⟨hre1, hre2⟩
  have hmem := stripToBall_mem_ball hw hζ
  have hd_st := (differentiableOn_stripToBall hw ζ hζ).differentiableAt
    ((isOpen_openStrip w).mem_nhds hζ)
  have hd_bs := (differentiableOn_ballToStrip (w := w) _ hmem).differentiableAt
    (isOpen_ball.mem_nhds hmem)
  have hchain : deriv (ballToStrip w) (stripToBall w ζ) * deriv (stripToBall w) ζ = 1 := by
    have hcomp_ev : ballToStrip w ∘ stripToBall w =ᶠ[𝓝 ζ] id :=
      Filter.eventually_of_mem ((isOpen_openStrip w).mem_nhds hζ) fun u hu ↦
        ballToStrip_stripToBall hw hu
    have h1 := (hd_bs.hasDerivAt.comp ζ hd_st.hasDerivAt).deriv
    rw [hcomp_ev.deriv_eq, deriv_id] at h1
    exact h1.symm
  have hder := (hQ (stripToBall w ζ) hmem).comp ζ hd_st.hasDerivAt
  dsimp only [g] at hder
  rw [ballToStrip_stripToBall hw hζ, mul_assoc, hchain, mul_one] at hder
  exact hder

/-- A function with zero complex derivative on a convex set is constant there. -/
theorem eq_const_on_convex {U : Set ℂ} (hU_conv : Convex ℝ U) {F : ℂ → ℂ}
    (hF : ∀ z ∈ U, HasDerivAt F 0 z) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∀ z ∈ U, F z = F z₀ := by
  intro z hz
  have h := hU_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw ↦ (hF w hw).hasDerivWithinAt) (fun _ _ ↦ norm_zero.le) hz₀ hz
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

/-- Transferring a local primitive along a chart transition `e₂.symm (T u) = e₁.symm u`. -/
theorem hasDerivAt_primitive_comp {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {α : OneForm X}
    {e₁ e₂ : OpenPartialHomeomorph X ℂ}
    (he₁ : e₁ ∈ maximalAtlas 𝓘(ℂ) 1 X) (he₂ : e₂ ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {T P₂ : ℂ → ℂ} {w : ℂ} (hw : w ∈ e₁.target) (hTw : T w ∈ e₂.target)
    (hT : DifferentiableAt ℂ T w)
    (hcomp : ∀ᶠ u in 𝓝 w, e₂.symm (T u) = e₁.symm u)
    (hP₂ : HasDerivAt P₂ (α.coeff e₂ (T w)) (T w)) :
    HasDerivAt (P₂ ∘ T) (α.coeff e₁ w) w := by
  have hy₁ : e₁.symm w ∈ e₁.source := e₁.map_target hw
  have hy_eq : e₂.symm (T w) = e₁.symm w := hcomp.self_of_nhds
  have hy₂ : e₁.symm w ∈ e₂.source := hy_eq ▸ e₂.map_target hTw
  have he₂_apply : e₂ (e₁.symm w) = T w := by rw [← hy_eq, e₂.right_inv hTw]
  have hT_ev : T =ᶠ[𝓝 w] e₂ ∘ e₁.symm := by
    filter_upwards [hcomp, hT.continuousAt.preimage_mem_nhds (e₂.open_target.mem_nhds hTw)]
      with u hu hTu
    simp only [Function.comp_apply, ← hu, e₂.right_inv hTu]
  have hcoeff := OneForm.coeff_eq_coeff_mul_deriv α he₂ he₁ hy₂ hy₁
  rw [e₁.right_inv hw, he₂_apply, ← hT_ev.deriv_eq] at hcoeff
  rw [hcoeff]
  exact hP₂.comp w hT.hasDerivAt

/-- Transferring the dipole principal part of `α` from `chartAt ℂ p₀` into
`gluedChart D (.face f₀)`, constructing a primitive `c₁⁻¹ * w⁻¹ + G₀ w` on `ball 0 1 \ {0}`
with `c₁ ≠ 0` and `G₀` analytic on `ball 0 1`. -/
theorem exists_dipole_facePrimitive (D : GluedRibbon) (f₀ : D.G.Face)
    {α : OneForm (GluedSurface D)} {r : ℝ} {g : ℂ → ℂ}
    (hr : 0 < r)
    (hholo : ∀ x : GluedSurface D, x ≠ GluedSurface.polePoint D f₀ → α.HolomorphicAt x)
    (hg_ana : AnalyticOnNhd ℂ g
      (ball (chartAt ℂ (GluedSurface.polePoint D f₀) (GluedSurface.polePoint D f₀)) r))
    (hprin : ∀ z ∈
      ball (chartAt ℂ (GluedSurface.polePoint D f₀) (GluedSurface.polePoint D f₀)) r \
        {chartAt ℂ (GluedSurface.polePoint D f₀) (GluedSurface.polePoint D f₀)},
      α.coeff (chartAt ℂ (GluedSurface.polePoint D f₀)) z =
        -((z - chartAt ℂ (GluedSurface.polePoint D f₀)
            (GluedSurface.polePoint D f₀))⁻¹ ^ 2) + g z) :
    ∃ (c₁ : ℂ) (G₀ : ℂ → ℂ),
      c₁ ≠ 0 ∧ AnalyticOnNhd ℂ G₀ (ball (0 : ℂ) 1) ∧
      ∀ w ∈ ball (0 : ℂ) 1 \ {0},
        HasDerivAt (fun u ↦ c₁⁻¹ * u⁻¹ + G₀ u)
          (α.coeff (GluedSurface.gluedChart D (.face f₀)) w) w := by
  classical
  set p₀ : GluedSurface D := GluedSurface.polePoint D f₀
  set c₀ := GluedSurface.gluedChart D (.face f₀)
  set c₁ch := chartAt ℂ p₀
  set z₀ : ℂ := c₁ch p₀
  have hc₀_atlas : c₀ ∈ maximalAtlas 𝓘(ℂ) 1 (GluedSurface D) :=
    GluedSurface.gluedChart_mem_maximalAtlas D (.face f₀)
  have hc₁_atlas : c₁ch ∈ maximalAtlas 𝓘(ℂ) 1 (GluedSurface D) :=
    IsManifold.chart_mem_maximalAtlas p₀
  have hp₀_c₀ : p₀ ∈ c₀.source := by
    rw [GluedSurface.gluedChart_source]
    exact ⟨⟨0, mem_ball_self zero_lt_one⟩, rfl⟩
  have hp₀_c₁ : p₀ ∈ c₁ch.source := mem_chart_source ℂ p₀
  have hc₀_p₀ : c₀ p₀ = 0 :=
    GluedSurface.gluedChart_apply_embed D (.face f₀) ⟨0, mem_ball_self zero_lt_one⟩
  set ψ : ℂ → ℂ := c₁ch ∘ c₀.symm
  have hψ_ana : AnalyticAt ℂ ψ 0 := by
    have h := TauCeti.analyticAt_symm_trans hc₀_atlas hc₁_atlas hp₀_c₀ hp₀_c₁
    rwa [hc₀_p₀] at h
  have hψ_zero : ψ 0 = z₀ := by
    simp only [ψ, Function.comp_apply, ← hc₀_p₀, c₀.left_inv hp₀_c₀]; rfl
  set c₁ : ℂ := deriv ψ 0
  have hc₁_ne : c₁ ≠ 0 := by
    have h := TauCeti.deriv_symm_trans_ne_zero hc₀_atlas hc₁_atlas hp₀_c₀ hp₀_c₁
    rwa [hc₀_p₀] at h
  let φ : ℂ → ℂ := dslope ψ 0
  have hφ_ana : AnalyticAt ℂ φ 0 := by
    obtain ⟨p, hp⟩ := hψ_ana
    exact ⟨_, hp.dslope_fslope⟩
  have hφ_zero : φ 0 = c₁ := dslope_same ψ 0
  let ψ₂ : ℂ → ℂ := dslope φ 0
  have hψ₂_ana : AnalyticAt ℂ ψ₂ 0 := by
    obtain ⟨p, hp⟩ := hφ_ana
    exact ⟨_, hp.dslope_fslope⟩
  let hrem : ℂ → ℂ := fun w ↦ -ψ₂ w / (c₁ * φ w)
  have hhrem_ana : AnalyticAt ℂ hrem 0 := by
    refine hψ₂_ana.neg.div (analyticAt_const.mul hφ_ana) ?_
    rw [hφ_zero]
    exact mul_ne_zero hc₁_ne hc₁_ne
  let R₀_near : ℂ → ℂ := fun w ↦ deriv hrem w + g (ψ w) * deriv ψ w
  have hg_ψ0 : AnalyticAt ℂ g (ψ 0) := by
    rw [hψ_zero]; exact hg_ana z₀ (mem_ball_self hr)
  have hR₀_near_ana : AnalyticAt ℂ R₀_near 0 :=
    hhrem_ana.deriv.add ((hg_ψ0.comp hψ_ana).mul hψ_ana.deriv)
  have hcoeff_ev := OneForm.coeff_eventuallyEq α hc₁_atlas hc₀_atlas hp₀_c₁ hp₀_c₀
  rw [hc₀_p₀] at hcoeff_ev
  have hψ_ne_ev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ψ w ≠ z₀ := by
    have hφ_ne : ∀ᶠ w in 𝓝 (0 : ℂ), φ w ≠ 0 :=
      hφ_ana.continuousAt.eventually_ne (hφ_zero.symm ▸ hc₁_ne)
    filter_upwards [nhdsWithin_le_nhds hφ_ne, self_mem_nhdsWithin] with w hwφ hw0
    have h1 : w * φ w = ψ w - z₀ := by
      have := sub_smul_dslope ψ 0 w
      rwa [sub_zero, smul_eq_mul, hψ_zero] at this
    intro heq
    rw [heq, sub_self] at h1
    exact mul_ne_zero hw0 hwφ h1
  have hmatch_ev : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      α.coeff c₀ w - (-(c₁⁻¹ * w⁻¹ ^ 2)) = R₀_near w := by
    have hψ_ball : ∀ᶠ w in 𝓝 (0 : ℂ), ψ w ∈ ball z₀ r :=
      hψ_ana.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (hψ_zero.symm ▸ mem_ball_self hr))
    have hφ_ne : ∀ᶠ w in 𝓝 (0 : ℂ), φ w ≠ 0 :=
      hφ_ana.continuousAt.eventually_ne (hφ_zero.symm ▸ hc₁_ne)
    have hψ_diff : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ ψ w :=
      hψ_ana.eventually_analyticAt.mono fun _ ha ↦ ha.differentiableAt
    have hrem_ev : ∀ᶠ w in 𝓝 (0 : ℂ),
        w ≠ 0 → hrem w = (ψ w - z₀)⁻¹ - (c₁ * w)⁻¹ := by
      filter_upwards [hφ_ne] with w hwφ hw0
      have h1 : w * φ w = ψ w - z₀ := by
        have := sub_smul_dslope ψ 0 w
        rwa [sub_zero, smul_eq_mul, hψ_zero] at this
      have h2 : w * ψ₂ w = φ w - c₁ := by
        have := sub_smul_dslope φ 0 w
        rwa [sub_zero, smul_eq_mul, hφ_zero] at this
      have hφ_eq : φ w = c₁ + w * ψ₂ w := by linear_combination -h2
      have hψ_sub : ψ w - z₀ = w * φ w := h1.symm
      dsimp only [hrem]
      rw [hψ_sub]
      field_simp [hw0, hwφ, hc₁_ne]
      rw [hφ_eq]
      ring
    filter_upwards [nhdsWithin_le_nhds hcoeff_ev, nhdsWithin_le_nhds hψ_ball,
      nhdsWithin_le_nhds hφ_ne, nhdsWithin_le_nhds hψ_diff,
      nhdsWithin_le_nhds hrem_ev.eventually_nhds, hψ_ne_ev, self_mem_nhdsWithin]
      with w hcw hwb _ hwd hrev hwne hw0
    have hrem_eq : hrem =ᶠ[𝓝 w] fun u ↦ (ψ u - z₀)⁻¹ - (c₁ * u)⁻¹ := by
      filter_upwards [hrev, isOpen_ne.mem_nhds hw0] with u hu hu0
      exact hu hu0
    have hd1 : HasDerivAt (fun u ↦ (ψ u - z₀)⁻¹)
        (-(deriv ψ w) / (ψ w - z₀) ^ 2) w :=
      (hwd.hasDerivAt.sub_const z₀).inv (sub_ne_zero.mpr hwne)
    have hd2 : HasDerivAt (fun u ↦ (c₁ * u)⁻¹) (-c₁ / (c₁ * w) ^ 2) w := by
      have hmul : HasDerivAt (fun u : ℂ ↦ c₁ * u) c₁ w := by
        simpa using (hasDerivAt_id' w).const_mul c₁
      exact hmul.inv (mul_ne_zero hc₁_ne hw0)
    have hsub : HasDerivAt (fun u ↦ (ψ u - z₀)⁻¹ - (c₁ * u)⁻¹)
        (-(deriv ψ w) / (ψ w - z₀) ^ 2 - (-c₁ / (c₁ * w) ^ 2)) w := hd1.sub hd2
    have hder_hrem : deriv hrem w =
        -(deriv ψ w) / (ψ w - z₀) ^ 2 - (-c₁ / (c₁ * w) ^ 2) := by
      rw [hrem_eq.deriv_eq, hsub.deriv]
    rw [hcw, Pi.mul_apply, Function.comp_apply, hprin (ψ w) ⟨hwb, hwne⟩]
    dsimp only [R₀_near]
    rw [hder_hrem]
    have h1 : ψ w - z₀ ≠ 0 := sub_ne_zero.mpr hwne
    field_simp [h1, hc₁_ne, hw0]
    ring
  let R₀ : ℂ → ℂ := fun w ↦
    if w = 0 then R₀_near 0 else α.coeff c₀ w - (-(c₁⁻¹ * w⁻¹ ^ 2))
  have hR₀_diff : DifferentiableOn ℂ R₀ (ball (0 : ℂ) 1) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      have hev : R₀ =ᶠ[𝓝 (0 : ℂ)] R₀_near := by
        filter_upwards [eventually_nhdsWithin_iff.mp hmatch_ev] with u hu
        by_cases hu0 : u = 0
        · simp [R₀, hu0]
        · simpa [R₀, hu0] using hu hu0
      exact (hR₀_near_ana.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hsrc : c₀.symm w ∈ c₀.source := c₀.map_target (by simpa [c₀] using hw)
      have hne_p₀ : c₀.symm w ≠ p₀ := by
        intro heq
        apply hw0
        have := congrArg c₀ heq
        rwa [c₀.right_inv (by simpa [c₀] using hw), hc₀_p₀] at this
      have hα_ana : AnalyticAt ℂ (α.coeff c₀) w := by
        have h1 := (OneForm.holomorphicAt_iff_of_mem_maximalAtlas hc₀_atlas hsrc).mp
          (hholo _ hne_p₀)
        rwa [c₀.right_inv (by simpa [c₀] using hw)] at h1
      have hdiff_sub : DifferentiableAt ℂ (fun u : ℂ ↦ α.coeff c₀ u - (-(c₁⁻¹ * u⁻¹ ^ 2))) w :=
        hα_ana.differentiableAt.sub
          (((differentiableAt_const _).mul ((differentiableAt_id.inv hw0).pow 2)).neg)
      have hev : R₀ =ᶠ[𝓝 w] fun u ↦ α.coeff c₀ u - (-(c₁⁻¹ * u⁻¹ ^ 2)) :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hw0) fun u hu ↦ by
          have hu0 : u ≠ 0 := hu
          simp [R₀, hu0]
      exact (hdiff_sub.congr_of_eventuallyEq hev).differentiableWithinAt
  obtain ⟨G₀, hG₀⟩ := hR₀_diff.isExactOn_ball
  have hG₀_diff : DifferentiableOn ℂ G₀ (ball (0 : ℂ) 1) := fun w hw ↦
    (hG₀ w hw).differentiableAt.differentiableWithinAt
  have hG₀_ana : AnalyticOnNhd ℂ G₀ (ball (0 : ℂ) 1) := hG₀_diff.analyticOnNhd isOpen_ball
  refine ⟨c₁, G₀, hc₁_ne, hG₀_ana, fun w ⟨hwb, hw0⟩ ↦ ?_⟩
  have hw0' : w ≠ 0 := hw0
  have hinv : HasDerivAt (fun u : ℂ ↦ c₁⁻¹ * u⁻¹) (-(c₁⁻¹ * w⁻¹ ^ 2)) w := by
    have h1 : HasDerivAt (fun u : ℂ ↦ u⁻¹) (-(w⁻¹ ^ 2)) w := by
      have h0 : HasDerivAt (fun u : ℂ ↦ u⁻¹) (-1 / w ^ 2) w := (hasDerivAt_id' w).inv hw0'
      have heq : (-1 : ℂ) / w ^ 2 = -(w⁻¹ ^ 2) := by rw [neg_div, one_div, inv_pow]
      rwa [heq] at h0
    have h2 : HasDerivAt (fun u : ℂ ↦ c₁⁻¹ * u⁻¹) (c₁⁻¹ * -(w⁻¹ ^ 2)) w := h1.const_mul c₁⁻¹
    rwa [mul_neg] at h2
  have hsum : HasDerivAt (fun u : ℂ ↦ c₁⁻¹ * u⁻¹ + G₀ u) (-(c₁⁻¹ * w⁻¹ ^ 2) + R₀ w) w :=
    hinv.add (hG₀ w hwb)
  have hR₀_val : R₀ w = α.coeff c₀ w - (-(c₁⁻¹ * w⁻¹ ^ 2)) := ite_eq_right hw0'
  have hval : -(c₁⁻¹ * w⁻¹ ^ 2) + R₀ w = α.coeff c₀ w := by rw [hR₀_val]; ring
  rwa [hval] at hsum

end ComplexHelpers

end TauCeti.RiemannSurface
