module

public import PaperLib.Optimization.Combinatorial.PseudoBoolean.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Analysis.Convex.Combination

/-!
# Polyhedral Projection, Boolean Quotients, Sign-Cone Decomposition, and Selector Overestimation

This module establishes (under standard Lean axioms) Fourier–Motzkin polyhedral projection and
Minkowski-sum closure for `TauCeti.IsConvexPolyhedron`, and completes the algebraic quotient,
signed-support cone decomposition, dual-cone / extreme-ray geometry, and monomial variable-selector
overestimation theory of multilinear pseudo-Boolean optimization.

## Main definitions

- `PaperLib.Optimization.PseudoBoolean.boolSupportOrderIso`: order isomorphism between
  $\iota \to \mathrm{Bool}$ and `Finset ι`.
- `PaperLib.Optimization.PseudoBoolean.booleanIdeal`,
  `PaperLib.Optimization.PseudoBoolean.evalQuotBooleanIdeal`,
  `PaperLib.Optimization.PseudoBoolean.quotientBooleanIdealEquiv`: Boolean idempotence ideal,
  quotient evaluation, and quotient multilinear isomorphism.
- `PaperLib.Optimization.PseudoBoolean.vertexIndicatorPoly`,
  `PaperLib.Optimization.PseudoBoolean.paritySaddlePoly`: Lagrange vertex indicators and the
  two-variable parity saddle polynomial.
- `PaperLib.Optimization.PseudoBoolean.IsPS`, `PaperLib.Optimization.PseudoBoolean.nnsPart`,
  `PaperLib.Optimization.PseudoBoolean.psPart`: purely nonlinear positively signed cone and
  canonical NNS / PS decomposition components.
- `PaperLib.Optimization.PseudoBoolean.evalIndVec`,
  `PaperLib.Optimization.PseudoBoolean.IsPolyVarSelector`,
  `PaperLib.Optimization.PseudoBoolean.selectorLinearPoly`: principal-downset indicator vectors,
  monomial variable selectors, and homogeneous linear overestimators.

## Main results

- `PaperLib.Optimization.PseudoBoolean.isConvexPolyhedron_snd_image`,
  `PaperLib.Optimization.PseudoBoolean.isConvexPolyhedron_pi_snd_image`,
  `PaperLib.Optimization.PseudoBoolean.isConvexPolyhedron_linearMap_image`,
  `PaperLib.Optimization.PseudoBoolean.isConvexPolyhedron_add`,
  `PaperLib.Optimization.PseudoBoolean.isConvexPolyhedron_finsetSum`: Fourier–Motzkin projection,
  linear images, and finite Minkowski sums of convex polyhedra.
- `PaperLib.Optimization.PseudoBoolean.card_degSlice_self`,
  `PaperLib.Optimization.PseudoBoolean.projSlice_degSlice_comp`,
  `PaperLib.Optimization.PseudoBoolean.projSlice_degSlice_zero_card`,
  `PaperLib.Optimization.PseudoBoolean.projSlice_degSlice_add_projSlice_degSlice`: degree-slice
  cardinality and projection calculus.
- `PaperLib.Optimization.PseudoBoolean.isCompl_multilinearSubmodule_booleanIdeal`,
  `PaperLib.Optimization.PseudoBoolean.eq_nnsPart_and_eq_psPart_of_add`,
  `PaperLib.Optimization.PseudoBoolean.eq_zero_of_mem_binaryNonnegCone_of_neg_mem`: Boolean ideal
  complementarity, unique signed-support decomposition, and pointedness of `binaryNonnegCone`.
- `PaperLib.Optimization.PseudoBoolean.eq_sum_evalCube_smul_vertexIndicatorPoly`,
  `PaperLib.Optimization.PseudoBoolean.interior_binaryNonnegCone`,
  `PaperLib.Optimization.PseudoBoolean.setOf_forall_mem_binaryNonnegCone_dotProduct_nonneg`,
  `PaperLib.Optimization.PseudoBoolean.isLeast_dotProduct_convexHull_evalIndVec`: dual evaluation
  basis, simplicial ray representation, interior, dual cone, and multilinear-polytope attainment.
- `PaperLib.Optimization.PseudoBoolean.selectorLinearPoly_sub_mem_binaryNonnegCone`,
  `PaperLib.Optimization.PseudoBoolean.exists_isPolyVarSelector_evalCube_eq`,
  `PaperLib.Optimization.PseudoBoolean.isLeast_evalCube_selectorLinearPoly`: exact pointwise linear
  overestimation of `IsPS` polynomials via variable selectors.

## References

- Endre Boros and Peter L. Hammer, *Pseudo-Boolean optimization*, Discrete Applied Mathematics
  123 (2002), no. 1–3, 155–225, `doi:10.1016/s0166-218x(01)00341-9`.
- Yves Crama and Peter L. Hammer, *Boolean Functions: Theory, Algorithms, and Applications*,
  Cambridge University Press, 2011, `doi:10.1017/cbo9780511852008`.
- Branko Grünbaum, *Convex Polytopes* (2nd ed.), Graduate Texts in Mathematics 221, Springer,
  2003, `doi:10.1007/978-1-4613-0019-9`.
- George B. Dantzig and B. Curtis Eaves, *Fourier–Motzkin elimination and its dual*, Journal of
  Combinatorial Theory, Series A 14 (1973), no. 3, 288–297, `doi:10.1016/0097-3165(73)90004-6`.
-/

public section

open scoped Pointwise

namespace PaperLib.Optimization.PseudoBoolean

/-! ### Fourier–Motzkin Projection, Linear Images, and Minkowski Sums of Convex Polyhedra -/

/-- **One-Variable Fourier–Motzkin Projection**: if $P \subseteq \mathbb{R} \times E$ is a convex
polyhedron in the product of $\mathbb{R}$ with a real topological vector space $E$, then its
coordinate projection $\mathrm{Prod.snd} '' P \subseteq E$ is also a convex polyhedron. -/
theorem isConvexPolyhedron_snd_image {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {P : Set (ℝ × E)}
    (hP : TauCeti.IsConvexPolyhedron P) : TauCeti.IsConvexPolyhedron (Prod.snd '' P) := by
  classical
  rw [TauCeti.isConvexPolyhedron_iff] at hP
  obtain ⟨n, g, rfl⟩ := hP
  let inrAff : E →ᴬ[ℝ] ℝ × E := (ContinuousLinearMap.inr ℝ ℝ E).toContinuousAffineMap
  let c : Fin n → ℝ := fun i ↦ (g i).contLinear (1, 0)
  let h : Fin n → (E →ᴬ[ℝ] ℝ) := fun i ↦ (g i).comp inrAff
  have hg_eq : ∀ (i : Fin n) (t : ℝ) (x : E), g i (t, x) = c i * t + h i x := by
    intro i t x
    have hdiff : ((t, x) : ℝ × E) - (0, x) = t • ((1 : ℝ), (0 : E)) := by ext <;> simp
    have hvsub := (g i).contLinear_apply_vsub (t, x) (0, x)
    simp only [vsub_eq_sub] at hvsub
    rw [hdiff, map_smul, smul_eq_mul] at hvsub
    have hhx : h i x = g i (0, x) := rfl
    change g i (t, x) = (g i).contLinear (1, 0) * t + h i x
    linarith
  let Ipos := {i : Fin n // 0 < c i}
  let Ineg := {j : Fin n // c j < 0}
  let Izero := {k : Fin n // c k = 0}
  let φ : Ipos × Ineg → (E →ᴬ[ℝ] ℝ) := fun p ↦ c p.1.1 • h p.2.1 + (-c p.2.1) • h p.1.1
  let ψ : Izero → (E →ᴬ[ℝ] ℝ) := fun k ↦ h k.1
  have hset : Prod.snd '' {p : ℝ × E | ∀ i, g i p ≤ 0} =
      {x : E | ∀ idx : (Ipos × Ineg) ⊕ Izero, Sum.elim φ ψ idx x ≤ 0} := by
    ext x
    simp only [Set.mem_image, Prod.exists, exists_eq_right, Set.mem_ofPred_eq, Sum.forall,
      Sum.elim_inl, Sum.elim_inr, Prod.forall]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨fun i j ↦ ?_, fun k ↦ ?_⟩
      · have hi := ht i.1; have hj := ht j.1
        rw [hg_eq] at hi hj
        change c i.1 * h j.1 x + (-c j.1) * h i.1 x ≤ 0
        nlinarith [i.2, j.2]
      · have hk := ht k.1; rw [hg_eq, k.2, zero_mul, zero_add] at hk; exact hk
    · rintro ⟨hpair, hzero⟩
      have hpair' : ∀ (i : Ipos) (j : Ineg), c i.1 * h j.1 x + (-c j.1) * h i.1 x ≤ 0 := hpair
      by_cases hpos_ne : Nonempty Ipos
      · let U : Finset ℝ := Finset.univ.image fun i : Ipos ↦ -h i.1 x / c i.1
        have hU_ne : U.Nonempty := (Finset.univ_nonempty (α := Ipos)).image _
        refine ⟨U.min' hU_ne, fun m ↦ ?_⟩
        rw [hg_eq]
        rcases lt_trichotomy (c m) 0 with hm_neg | hm_zero | hm_pos
        · obtain ⟨i₀, -, hi₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem U hU_ne)
          have hp := hpair' i₀ ⟨m, hm_neg⟩
          have hci₀ : 0 < c i₀.1 := i₀.2
          have hcalc : c i₀.1 * (c m * (-h i₀.1 x / c i₀.1) + h m x) =
              c i₀.1 * h m x + (-c m) * h i₀.1 x := by
            have hmul : c i₀.1 * (-h i₀.1 x / c i₀.1) = -h i₀.1 x :=
              mul_div_cancel₀ _ hci₀.ne'
            linear_combination c m * hmul
          rw [← hi₀_eq]
          exact nonpos_of_mul_nonpos_right (by linarith) hci₀
        · rw [hm_zero, zero_mul, zero_add]; exact hzero ⟨m, hm_zero⟩
        · have hle := Finset.min'_le U _
            (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨m, hm_pos⟩ : Ipos)))
          linarith [(le_div_iff₀ hm_pos).mp hle]
      · by_cases hneg_ne : Nonempty Ineg
        · let L : Finset ℝ := Finset.univ.image fun j : Ineg ↦ h j.1 x / (-c j.1)
          have hL_ne : L.Nonempty := (Finset.univ_nonempty (α := Ineg)).image _
          refine ⟨L.max' hL_ne, fun m ↦ ?_⟩
          rw [hg_eq]
          rcases lt_trichotomy (c m) 0 with hm_neg | hm_zero | hm_pos
          · have hle := Finset.le_max' L _
              (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨m, hm_neg⟩ : Ineg)))
            linarith [(div_le_iff₀ (neg_pos.mpr hm_neg)).mp hle]
          · rw [hm_zero, zero_mul, zero_add]; exact hzero ⟨m, hm_zero⟩
          · exact False.elim (hpos_ne ⟨⟨m, hm_pos⟩⟩)
        · refine ⟨0, fun m ↦ ?_⟩
          rw [hg_eq, mul_zero, zero_add]
          rcases lt_trichotomy (c m) 0 with hm_neg | hm_zero | hm_pos
          · exact False.elim (hneg_ne ⟨⟨m, hm_neg⟩⟩)
          · exact hzero ⟨m, hm_zero⟩
          · exact False.elim (hpos_ne ⟨⟨m, hm_pos⟩⟩)
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall (Sum.elim φ ψ)

private lemma isConvexPolyhedron_fin_pi_snd_image :
    ∀ (m : ℕ) {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] {P : Set ((Fin m → ℝ) × E)},
      TauCeti.IsConvexPolyhedron P → TauCeti.IsConvexPolyhedron (Prod.snd '' P)
  | 0, E, _, _, _, _, P, hP => by
    let inr0 := (ContinuousLinearMap.inr ℝ (Fin 0 → ℝ) E).toContinuousAffineMap
    have hset : Prod.snd '' P = inr0 ⁻¹' P := by
      ext x; simp only [Set.mem_image, Prod.exists, exists_eq_right, Set.mem_preimage]
      exact ⟨fun ⟨u, hu⟩ ↦ by rwa [Subsingleton.elim u 0] at hu, fun hx ↦ ⟨0, hx⟩⟩
    rw [hset]; exact hP.preimage inr0
  | m + 1, E, _, _, _, _, P, hP => by
    let fstR := ContinuousLinearMap.fst ℝ ℝ ((Fin m → ℝ) × E)
    let sndR := ContinuousLinearMap.snd ℝ ℝ ((Fin m → ℝ) × E)
    let midPi := (ContinuousLinearMap.fst ℝ (Fin m → ℝ) E).comp sndR
    let sndE := (ContinuousLinearMap.snd ℝ (Fin m → ℝ) E).comp sndR
    let consCLM : ℝ × ((Fin m → ℝ) × E) →L[ℝ] (Fin (m + 1) → ℝ) :=
      ContinuousLinearMap.pi fun i ↦
        Fin.cases fstR (fun j ↦ (ContinuousLinearMap.proj j).comp midPi) i
    let A := (consCLM.prod sndE).toContinuousAffineMap
    have hA : ∀ (t : ℝ) (u : Fin m → ℝ) (x : E), A (t, (u, x)) = (Fin.cons t u, x) := by
      intro t u x; ext i; · refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl
      · rfl
    have hset : Prod.snd '' P = Prod.snd '' (Prod.snd '' (A ⁻¹' P)) := by
      ext x; simp only [Set.mem_image, Prod.exists, exists_eq_right, Set.mem_preimage, hA]
      exact ⟨fun ⟨v, hv⟩ ↦ ⟨Fin.tail v, v 0, by rwa [Fin.cons_self_tail]⟩,
        fun ⟨u, t, htu⟩ ↦ ⟨Fin.cons t u, htu⟩⟩
    rw [hset]
    exact isConvexPolyhedron_fin_pi_snd_image m (isConvexPolyhedron_snd_image (hP.preimage A))

/-- **Finite-Coordinate Fourier–Motzkin Projection**: for any finite index type $\iota$ and real
topological vector space $E$, projecting a convex polyhedron $P \subseteq (\iota \to \mathbb{R})
\times E$ onto $E$ yields a convex polyhedron $\mathrm{Prod.snd} '' P$. -/
theorem isConvexPolyhedron_pi_snd_image {ι E : Type*} [Finite ι] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {P : Set ((ι → ℝ) × E)}
    (hP : TauCeti.IsConvexPolyhedron P) : TauCeti.IsConvexPolyhedron (Prod.snd '' P) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let B := ((ContinuousLinearMap.pi fun i ↦
      (ContinuousLinearMap.proj (e i)).comp
        (ContinuousLinearMap.fst ℝ (Fin (Fintype.card ι) → ℝ) E)).prod
      (ContinuousLinearMap.snd ℝ (Fin (Fintype.card ι) → ℝ) E)).toContinuousAffineMap
  have hset : Prod.snd '' P = Prod.snd '' (B ⁻¹' P) := by
    ext x
    simp only [Set.mem_image, Prod.exists, exists_eq_right, Set.mem_preimage]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨fun k ↦ y (e.symm k), ?_⟩, fun ⟨u, hu⟩ ↦ ⟨fun i ↦ u (e i), hu⟩⟩
    change (fun i ↦ y (e.symm (e i)), x) ∈ P; simpa using hy
  rw [hset]
  exact isConvexPolyhedron_fin_pi_snd_image (Fintype.card ι) (hP.preimage B)

private lemma continuous_sum_finset {X α : Type*} [TopologicalSpace X] (s : Finset α)
    (φ : α → X → ℝ) (hφ : ∀ a ∈ s, Continuous (φ a)) :
    Continuous (fun x : X ↦ ∑ a ∈ s, φ a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x : X ↦ ∑ b ∈ insert a s, φ b x) = φ a + fun x ↦ ∑ b ∈ s, φ b x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))

/-- **Linear Images of Finite-Dimensional Convex Polyhedra**: for finite index types $\iota$ and
$\kappa$, the image of any convex polyhedron $P \subseteq \iota \to \mathbb{R}$ under an
$\mathbb{R}$-linear map $L : (\iota \to \mathbb{R}) \to_\mathbb{R} (\kappa \to \mathbb{R})$ is a
convex polyhedron. -/
theorem isConvexPolyhedron_linearMap_image {ι κ : Type*} [Finite ι] [Finite κ]
    (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) {P : Set (ι → ℝ)} (hP : TauCeti.IsConvexPolyhedron P) :
    TauCeti.IsConvexPolyhedron (L '' P) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hL_cont : Continuous L := by
    refine continuous_pi fun k ↦ ?_
    have hfun : (fun x : ι → ℝ ↦ L x k) = fun x ↦ ∑ i : ι, x i * L (Pi.single i 1) k := by
      ext x; conv_lhs => rw [← Finset.univ_sum_single x]
      simp only [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs : Pi.single i (x i) = x i • Pi.single (M := fun _ : ι ↦ ℝ) i 1 := by
        ext j; by_cases h : j = i <;> simp [h]
      rw [hs, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    exact continuous_sum_finset Finset.univ _ fun i _ ↦ (continuous_apply i).mul continuous_const
  let Lclm : (ι → ℝ) →L[ℝ] (κ → ℝ) := ⟨L, hL_cont⟩
  let fstCLM := ContinuousLinearMap.fst ℝ (ι → ℝ) (κ → ℝ)
  let diffCLM := Lclm.comp fstCLM - ContinuousLinearMap.snd ℝ (ι → ℝ) (κ → ℝ)
  let ineq₁ : κ → ((ι → ℝ) × (κ → ℝ) →ᴬ[ℝ] ℝ) := fun k ↦
    ((ContinuousLinearMap.proj k).comp diffCLM).toContinuousAffineMap
  let ineq₂ : κ → ((ι → ℝ) × (κ → ℝ) →ᴬ[ℝ] ℝ) := fun k ↦
    (-((ContinuousLinearMap.proj k).comp diffCLM)).toContinuousAffineMap
  let G : Set ((ι → ℝ) × (κ → ℝ)) :=
    fstCLM.toContinuousAffineMap ⁻¹' P ∩
      ({p | ∀ k, ineq₁ k p ≤ 0} ∩ {p | ∀ k, ineq₂ k p ≤ 0})
  have hG : TauCeti.IsConvexPolyhedron G :=
    (hP.preimage fstCLM.toContinuousAffineMap).inter
      ((TauCeti.isConvexPolyhedron_setOf_forall ineq₁).inter
        (TauCeti.isConvexPolyhedron_setOf_forall ineq₂))
  have hset : L '' P = Prod.snd '' G := by
    ext y
    simp only [Set.mem_image, Prod.exists, exists_eq_right, G, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, fun k ↦ by change L x k - L x k ≤ 0; linarith,
        fun k ↦ by change -(L x k - L x k) ≤ 0; linarith⟩
    · rintro ⟨x, hx, h1, h2⟩
      exact ⟨x, hx, funext fun k ↦ by
        have hk1 : L x k - y k ≤ 0 := h1 k
        have hk2 : -(L x k - y k) ≤ 0 := h2 k
        linarith⟩
  rw [hset]; exact isConvexPolyhedron_pi_snd_image hG

/-- **Minkowski Sum of Convex Polyhedra**: in $\kappa \to \mathbb{R}$ for finite $\kappa$, the
pointwise sum $P + Q$ of two convex polyhedra is a convex polyhedron. -/
theorem isConvexPolyhedron_add {κ : Type*} [Finite κ] {P Q : Set (κ → ℝ)}
    (hP : TauCeti.IsConvexPolyhedron P) (hQ : TauCeti.IsConvexPolyhedron Q) :
    TauCeti.IsConvexPolyhedron (P + Q) := by
  let fstAff := (ContinuousLinearMap.fst ℝ (κ → ℝ) (κ → ℝ)).toContinuousAffineMap
  let subAff := (ContinuousLinearMap.snd ℝ (κ → ℝ) (κ → ℝ) -
    ContinuousLinearMap.fst ℝ (κ → ℝ) (κ → ℝ)).toContinuousAffineMap
  have hS : TauCeti.IsConvexPolyhedron (fstAff ⁻¹' P ∩ subAff ⁻¹' Q) :=
    (hP.preimage fstAff).inter (hQ.preimage subAff)
  have hset : P + Q = Prod.snd '' (fstAff ⁻¹' P ∩ subAff ⁻¹' Q) := by
    ext z
    simp only [Set.mem_add, Set.mem_image, Prod.exists, exists_eq_right, Set.mem_inter_iff,
      Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hx, by simpa [subAff] using hy⟩
    · rintro ⟨x, hx, hzx⟩; exact ⟨x, hx, z - x, hzx, add_sub_cancel x z⟩
  rw [hset]; exact isConvexPolyhedron_pi_snd_image hS

/-- **Finite Minkowski Sum of Convex Polyhedra**: in $\kappa \to \mathbb{R}$ for finite $\kappa$,
any finite sum $\sum_{a \in s} P_a$ of convex polyhedra is a convex polyhedron. -/
theorem isConvexPolyhedron_finsetSum {α κ : Type*} [Finite κ] (s : Finset α)
    {P : α → Set (κ → ℝ)} (hP : ∀ a ∈ s, TauCeti.IsConvexPolyhedron (P a)) :
    TauCeti.IsConvexPolyhedron (∑ a ∈ s, P a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hzero : (0 : Set (κ → ℝ)) = (0 : (Fin 0 → ℝ) →ₗ[ℝ] (κ → ℝ)) '' Set.univ := by
      ext y; simp
    rw [hzero]; exact isConvexPolyhedron_linearMap_image 0 TauCeti.isConvexPolyhedron_univ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isConvexPolyhedron_add (hP a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hP b (Finset.mem_insert_of_mem hb))

/-! ### Support-Set Order Isomorphism, Slice Cardinalities, and Slice Projection Calculus -/

/-- In the pointwise order on $\iota \to \mathrm{Bool}$ over a finite index type, $\alpha \le \beta$
holds if and only if `BooleanFunction.boolSupport α ⊆ BooleanFunction.boolSupport β`. -/
lemma le_iff_boolSupport_subset {ι : Type*} [Fintype ι] {α β : ι → Bool} :
    α ≤ β ↔ BooleanFunction.boolSupport α ⊆ BooleanFunction.boolSupport β := by
  rw [← Finset.coe_subset, BooleanFunction.coe_boolSupport, BooleanFunction.coe_boolSupport,
    BooleanFunction.le_iff_trueSet_subset]

/-- Order isomorphism between the Boolean hypercube $\iota \to \mathrm{Bool}$ (ordered pointwise)
and $\mathrm{Finset}\,\iota$ (ordered by inclusion), sending $\alpha$ to
`BooleanFunction.boolSupport α` and $S$ to `fun i ↦ decide (i ∈ S)`. -/
@[expose] def boolSupportOrderIso {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (ι → Bool) ≃o Finset ι where
  toFun := BooleanFunction.boolSupport
  invFun S i := decide (i ∈ S)
  left_inv α := by
    ext i; change decide (i ∈ BooleanFunction.boolSupport α) = α i
    cases hα : α i <;> simp [hα]
  right_inv S := by ext i; simp
  map_rel_iff' := le_iff_boolSupport_subset.symm

lemma boolSupportOrderIso_def {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (boolSupportOrderIso : (ι → Bool) → Finset ι) = BooleanFunction.boolSupport := rfl

@[simp, grind =]
lemma boolSupportOrderIso_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → Bool) :
    boolSupportOrderIso α = BooleanFunction.boolSupport α := rfl

@[simp, grind =]
lemma boolSupportOrderIso_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (i : ι) : boolSupportOrderIso.symm S i = decide (i ∈ S) := rfl

/-- Coordinate-sum formula $\|\alpha\|_0 = \sum_{i \in \iota} (\alpha_i).\mathrm{toNat}$ for
`PaperLib.Optimization.PseudoBoolean.monomialDeg`. -/
lemma monomialDeg_eq_sum_toNat {ι : Type*} [Fintype ι] (α : ι → Bool) :
    monomialDeg α = ∑ i : ι, (α i).toNat := by
  rw [monomialDeg_def, BooleanFunction.boolSupport_def, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by cases α i <;> rfl

/-- Exact binomial cardinality $|\mathbb{B}_{k:k}| = \binom{|\iota|}{k}$ of the homogeneous
degree-$k$ slice `degSlice k k`. -/
theorem card_degSlice_self {ι : Type*} [Fintype ι] (k : ℕ) :
    (degSlice (ι := ι) k k).card = (Fintype.card ι).choose k := by
  classical
  have hmap : (degSlice (ι := ι) k k).map boolSupportOrderIso.toEquiv.toEmbedding =
      Finset.univ.powersetCard k := by
    ext S
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, OrderIso.coe_toEquiv,
      boolSupportOrderIso_apply, mem_degSlice_iff, ← Nat.le_antisymm_iff, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    refine ⟨fun ⟨α, hdeg, hS⟩ ↦ by rw [← hS, ← monomialDeg_def]; exact hdeg.symm, fun hcard ↦ ?_⟩
    refine ⟨boolSupportOrderIso.symm S, ?_, boolSupportOrderIso.apply_symm_apply S⟩
    rw [monomialDeg_def, ← boolSupportOrderIso_apply, boolSupportOrderIso.apply_symm_apply, hcard]
  rw [← Finset.card_map boolSupportOrderIso.toEquiv.toEmbedding, hmap, Finset.card_powersetCard,
    Finset.card_univ]

/-- Composition law $\Pi_{a:b} \circ \Pi_{c:d} = \Pi_{\max(a,c):\min(b,d)}$ for degree-slice
projections. -/
theorem projSlice_degSlice_comp {ι R : Type*} [Fintype ι] [Zero R] (a b c d : ℕ)
    (f : (ι → Bool) → R) :
    projSlice (degSlice a b) (projSlice (degSlice c d) f) =
      projSlice (degSlice (max a c) (min b d)) f := by
  ext α
  by_cases hab : α ∈ degSlice a b
  · rw [projSlice_apply_of_mem _ hab]
    by_cases hcd : α ∈ degSlice c d
    · rcases mem_degSlice_iff.mp hab with ⟨ha, hb⟩
      rcases mem_degSlice_iff.mp hcd with ⟨hc, hd⟩
      rw [projSlice_apply_of_mem f hcd,
        projSlice_apply_of_mem f (mem_degSlice_iff.mpr ⟨max_le ha hc, le_min hb hd⟩)]
    · have hnot : α ∉ degSlice (max a c) (min b d) := fun hboth ↦ by
        rcases mem_degSlice_iff.mp hboth with ⟨hac, hbd⟩
        exact hcd
          (mem_degSlice_iff.mpr ⟨(le_max_right a c).trans hac, hbd.trans (min_le_right b d)⟩)
      rw [projSlice_apply_of_notMem f hcd, projSlice_apply_of_notMem f hnot]
  · have hnot : α ∉ degSlice (max a c) (min b d) := fun hboth ↦ by
      rcases mem_degSlice_iff.mp hboth with ⟨hac, hbd⟩
      exact hab (mem_degSlice_iff.mpr ⟨(le_max_left a c).trans hac, hbd.trans (min_le_left b d)⟩)
    rw [projSlice_apply_of_notMem _ hab, projSlice_apply_of_notMem f hnot]

/-- Projecting onto the full degree range $\mathbb{B}_{0:|\iota|}$ acts as the identity. -/
@[simp, grind =]
theorem projSlice_degSlice_zero_card {ι R : Type*} [Fintype ι] [Zero R] (f : (ι → Bool) → R) :
    projSlice (degSlice 0 (Fintype.card ι)) f = f := by
  ext α
  exact projSlice_apply_of_mem f (mem_degSlice_iff.mpr ⟨Nat.zero_le _, monomialDeg_le_card α⟩)

/-- Complementary degree-threshold decomposition $\Pi_{0:k} f + \Pi_{k+1:|\iota|} f = f$. -/
theorem projSlice_degSlice_add_projSlice_degSlice {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (k : ℕ) (f : (ι → Bool) → R) :
    projSlice (degSlice 0 k) f + projSlice (degSlice (k + 1) (Fintype.card ι)) f = f := by
  ext α
  change projSlice (degSlice 0 k) f α + projSlice (degSlice (k + 1) (Fintype.card ι)) f α = f α
  by_cases hle : monomialDeg α ≤ k
  · have hnot : α ∉ degSlice (k + 1) (Fintype.card ι) := fun hm ↦ by
      have := (mem_degSlice_iff.mp hm).1; omega
    rw [projSlice_apply_of_mem f (mem_degSlice_iff.mpr ⟨Nat.zero_le _, hle⟩),
      projSlice_apply_of_notMem f hnot, add_zero]
  · rw [projSlice_apply_of_notMem f (fun hm ↦ hle (mem_degSlice_iff.mp hm).2),
      projSlice_apply_of_mem f (mem_degSlice_iff.mpr ⟨by omega, monomialDeg_le_card α⟩), zero_add]

/-! ### Boolean Idempotence Ideal and Quotient Multilinear Isomorphism -/

/-- The Boolean idempotence ideal $I_{\mathrm{Bool}} := \langle X_i^2 - X_i : i \in \iota \rangle$
inside $R[X_i : i \in \iota]$. -/
@[expose] noncomputable def booleanIdeal (ι R : Type*) [CommRing R] : Ideal (MvPolynomial ι R) :=
  Ideal.span (Set.range fun i : ι ↦ MvPolynomial.X i ^ 2 - MvPolynomial.X i)

lemma booleanIdeal_def (ι R : Type*) [CommRing R] :
    booleanIdeal ι R =
      Ideal.span (Set.range fun i : ι ↦ MvPolynomial.X i ^ 2 - MvPolynomial.X i) := rfl

lemma X_sq_sub_X_mem_booleanIdeal {ι R : Type*} [CommRing R] (i : ι) :
    MvPolynomial.X i ^ 2 - MvPolynomial.X i ∈ booleanIdeal ι R :=
  Ideal.subset_span ⟨i, rfl⟩

/-- For every $i \in \iota$ and $k \ge 1$, $X_i^k - X_i \in I_{\mathrm{Bool}}$. -/
lemma X_pow_sub_X_mem_booleanIdeal {ι R : Type*} [CommRing R] (i : ι) :
    ∀ {k : ℕ}, 1 ≤ k → MvPolynomial.X i ^ k - MvPolynomial.X i ∈ booleanIdeal ι R
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp [pow_one]
  | k + 2, _ => by
    have hih := X_pow_sub_X_mem_booleanIdeal (R := R) i (Nat.succ_le_succ (Nat.zero_le k))
    have hident : MvPolynomial.X (R := R) i ^ (k + 2) - MvPolynomial.X i =
        MvPolynomial.X i * (MvPolynomial.X i ^ (k + 1) - MvPolynomial.X i) +
          (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by ring
    rw [hident]
    exact (booleanIdeal ι R).add_mem ((booleanIdeal ι R).mul_mem_left _ hih)
      (X_sq_sub_X_mem_booleanIdeal i)

private lemma prod_sub_prod_mem_ideal {α A : Type*} [CommRing A] (I : Ideal A)
    (s : Finset α) (u v : α → A) (huv : ∀ a ∈ s, u a - v a ∈ I) :
    (∏ a ∈ s, u a) - (∏ a ∈ s, v a) ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hident : u a * (∏ b ∈ s, u b) - v a * (∏ b ∈ s, v b) =
        (∏ b ∈ s, u b) * (u a - v a) + v a * ((∏ b ∈ s, u b) - ∏ b ∈ s, v b) := by ring
    rw [hident]
    exact I.add_mem (I.mul_mem_left _ (huv a (Finset.mem_insert_self a s)))
      (I.mul_mem_left _ (ih fun b hb ↦ huv b (Finset.mem_insert_of_mem hb)))

/-- Every multivariate polynomial $P \in R[X_i : i \in \iota]$ is congruent modulo
`booleanIdeal ι R` to an element of `multilinearSubmodule`. -/
lemma exists_mem_multilinearSubmodule_sub_mem_booleanIdeal {ι R : Type*} [CommRing R]
    (P : MvPolynomial ι R) :
    ∃ Q ∈ multilinearSubmodule (ι := ι) (R := R), P - Q ∈ booleanIdeal ι R := by
  refine MvPolynomial.induction_on' P (fun m c ↦ ?_) fun p q ⟨Qp, hQp, hp⟩ ⟨Qq, hQq, hq⟩ ↦ ?_
  · let m' : ι →₀ ℕ :=
      { support := m.support
        toFun := fun i ↦ if m i = 0 then 0 else 1
        mem_support_toFun := fun i ↦ by simp }
    have hm'_ml : MvPolynomial.monomial m' c ∈ multilinearSubmodule (ι := ι) (R := R) := by
      intro n hn i; classical
      rcases eq_or_ne n m' with rfl | hne
      · change (if m i = 0 then 0 else 1) ≤ 1; split_ifs <;> omega
      · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hne h.symm)] at hn
        exact False.elim (hn rfl)
    refine ⟨MvPolynomial.monomial m' c, hm'_ml, ?_⟩
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, ← mul_sub]
    refine (booleanIdeal ι R).mul_mem_left (MvPolynomial.C c) ?_
    change (∏ i ∈ m.support, MvPolynomial.X i ^ m i) -
      (∏ i ∈ m.support, MvPolynomial.X i ^ (if m i = 0 then 0 else 1)) ∈ booleanIdeal ι R
    refine prod_sub_prod_mem_ideal (booleanIdeal ι R) m.support _ _ fun i hi ↦ ?_
    have hmi_ne : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
    simp only [hmi_ne, ↓reduceIte, pow_one]
    exact X_pow_sub_X_mem_booleanIdeal i (Nat.one_le_iff_ne_zero.mpr hmi_ne)
  · refine ⟨Qp + Qq, (multilinearSubmodule (ι := ι) (R := R)).add_mem hQp hQq, ?_⟩
    have hident : p + q - (Qp + Qq) = (p - Qp) + (q - Qq) := by ring
    rw [hident]; exact (booleanIdeal ι R).add_mem hp hq

lemma eval_boolIndicator_eq_zero_of_mem_booleanIdeal {ι R : Type*} [CommRing R]
    {P : MvPolynomial ι R} (hP : P ∈ booleanIdeal ι R) (x : ι → Bool) :
    MvPolynomial.eval (fun i ↦ if x i then (1 : R) else 0) P = 0 := by
  let bVec : ι → R := fun i ↦ if x i then 1 else 0
  have hle : booleanIdeal ι R ≤ RingHom.ker (MvPolynomial.eval bVec) := by
    rw [booleanIdeal_def, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [map_sub, map_pow, MvPolynomial.eval_X, bVec]
    cases x i <;> simp
  exact RingHom.mem_ker.mp (hle hP)

/-- On a finite index set $\iota$, `multilinearSubmodule` and `booleanIdeal ι R` intersect
trivially. -/
theorem multilinearSubmodule_inf_booleanIdeal {ι R : Type*} [Finite ι] [CommRing R] :
    multilinearSubmodule (ι := ι) (R := R) ⊓ (booleanIdeal ι R).restrictScalars R = ⊥ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [eq_bot_iff]
  rintro P ⟨hP_ml, hP_id⟩
  have hP_bool : P ∈ booleanIdeal ι R := hP_id
  rw [Submodule.mem_bot]
  let f : (ι → Bool) → R := multilinearEquiv.symm ⟨P, hP_ml⟩
  have hfP : toMvPolynomial f = P :=
    congr_arg Subtype.val (multilinearEquiv.apply_symm_apply ⟨P, hP_ml⟩)
  have hf0 : f = 0 := evalCube_inj <| funext fun x ↦ by
    rw [evalCube_zero, ← evalReal_boolIndicator, ← eval_toMvPolynomial, hfP]
    exact eval_boolIndicator_eq_zero_of_mem_booleanIdeal hP_bool x
  rw [← hfP, hf0, ← coe_multilinearEquiv_apply, map_zero, Submodule.coe_zero]

/-- On a finite index set $\iota$, `multilinearSubmodule` and `booleanIdeal ι R` are complementary
$R$-submodules of `MvPolynomial ι R`:
$R[X_i : i \in \iota] = M_{\mathrm{ml}}(R; \iota) \oplus I_{\mathrm{Bool}}$. -/
theorem isCompl_multilinearSubmodule_booleanIdeal {ι R : Type*} [Finite ι] [CommRing R] :
    IsCompl (multilinearSubmodule (ι := ι) (R := R)) ((booleanIdeal ι R).restrictScalars R) := by
  refine IsCompl.of_eq multilinearSubmodule_inf_booleanIdeal ?_
  rw [eq_top_iff]
  intro P _
  obtain ⟨Q, hQ, hsub⟩ := exists_mem_multilinearSubmodule_sub_mem_booleanIdeal P
  rw [← add_sub_cancel Q P]
  exact Submodule.add_mem_sup hQ hsub

/-- Evaluation of a quotient class in `MvPolynomial ι R ⧸ booleanIdeal ι R` on the Boolean
hypercube $\iota \to \mathrm{Bool}$. -/
@[expose] noncomputable def evalQuotBooleanIdeal {ι R : Type*} [CommRing R]
    (q : MvPolynomial ι R ⧸ booleanIdeal ι R) (x : ι → Bool) : R :=
  Ideal.Quotient.lift (booleanIdeal ι R)
    (MvPolynomial.eval fun i ↦ if x i then (1 : R) else 0)
    (fun _ hP ↦ eval_boolIndicator_eq_zero_of_mem_booleanIdeal hP x) q

lemma evalQuotBooleanIdeal_def {ι R : Type*} [CommRing R]
    (q : MvPolynomial ι R ⧸ booleanIdeal ι R) (x : ι → Bool) :
    evalQuotBooleanIdeal q x =
      Ideal.Quotient.lift (booleanIdeal ι R)
        (MvPolynomial.eval fun i ↦ if x i then (1 : R) else 0)
        (fun _ hP ↦ eval_boolIndicator_eq_zero_of_mem_booleanIdeal hP x) q := rfl

@[simp, grind =]
lemma evalQuotBooleanIdeal_mk {ι R : Type*} [CommRing R] (P : MvPolynomial ι R) (x : ι → Bool) :
    evalQuotBooleanIdeal (Ideal.Quotient.mk (booleanIdeal ι R) P) x =
      MvPolynomial.eval (fun i ↦ if x i then (1 : R) else 0) P := rfl

/-- Canonical $R$-linear isomorphism $(\iota \to \mathrm{Bool}) \to R \simeq_R
R[X_i : i \in \iota] / I_{\mathrm{Bool}}$ identifying multilinear pseudo-Boolean coefficient vectors
with quotient classes modulo $I_{\mathrm{Bool}} = \langle X_i^2 - X_i \rangle$. -/
@[expose] noncomputable def quotientBooleanIdealEquiv {ι R : Type*} [Fintype ι] [CommRing R] :
    ((ι → Bool) → R) ≃ₗ[R] (MvPolynomial ι R ⧸ booleanIdeal ι R) where
  toFun f := Ideal.Quotient.mk (booleanIdeal ι R) (toMvPolynomial f)
  map_add' f g := by simp only [← coe_multilinearEquiv_apply, map_add, Submodule.coe_add]
  map_smul' c f := by
    simp only [← coe_multilinearEquiv_apply, map_smul, Submodule.coe_smul_of_tower,
      RingHom.id_apply]; rfl
  invFun q := mobiusCoeff (evalQuotBooleanIdeal q)
  left_inv f := by
    dsimp only
    have heval : evalQuotBooleanIdeal
        (Ideal.Quotient.mk (booleanIdeal ι R) (toMvPolynomial f)) = evalCube f :=
      funext fun x ↦ by rw [evalQuotBooleanIdeal_mk, eval_toMvPolynomial, evalReal_boolIndicator]
    rw [heval, mobiusCoeff_evalCube]
  right_inv q := Quotient.inductionOn' q fun P ↦ by
    dsimp only
    obtain ⟨Q, hQ, hPQ⟩ := exists_mem_multilinearSubmodule_sub_mem_booleanIdeal P
    let f : (ι → Bool) → R := multilinearEquiv.symm ⟨Q, hQ⟩
    have hfQ : toMvPolynomial f = Q :=
      congr_arg Subtype.val (multilinearEquiv.apply_symm_apply ⟨Q, hQ⟩)
    have hmk : Ideal.Quotient.mk (booleanIdeal ι R) P =
        Ideal.Quotient.mk (booleanIdeal ι R) (toMvPolynomial f) := by
      rw [hfQ, Ideal.Quotient.eq]; exact hPQ
    change Ideal.Quotient.mk (booleanIdeal ι R)
      (toMvPolynomial (mobiusCoeff (evalQuotBooleanIdeal
        (Ideal.Quotient.mk (booleanIdeal ι R) P)))) = Ideal.Quotient.mk (booleanIdeal ι R) P
    rw [hmk]
    have heval : evalQuotBooleanIdeal
        (Ideal.Quotient.mk (booleanIdeal ι R) (toMvPolynomial f)) = evalCube f :=
      funext fun x ↦ by rw [evalQuotBooleanIdeal_mk, eval_toMvPolynomial, evalReal_boolIndicator]
    rw [heval, mobiusCoeff_evalCube]

@[simp, grind =]
lemma quotientBooleanIdealEquiv_apply {ι R : Type*} [Fintype ι] [CommRing R]
    (f : (ι → Bool) → R) :
    quotientBooleanIdealEquiv f = Ideal.Quotient.mk (booleanIdeal ι R) (toMvPolynomial f) := rfl

@[simp, grind =]
lemma quotientBooleanIdealEquiv_symm_apply {ι R : Type*} [Fintype ι] [CommRing R]
    (q : MvPolynomial ι R ⧸ booleanIdeal ι R) :
    quotientBooleanIdealEquiv.symm q = mobiusCoeff (evalQuotBooleanIdeal q) := rfl

/-! ### Lagrange Vertex Indicators and the Parity Saddle Example -/

/-- The Lagrange vertex-indicator multilinear polynomial $f^{(y)} := \mu(\delta_y)$ taking value $1$
at $y : \iota \to \mathrm{Bool}$ and $0$ at all other vertices of $\{0, 1\}^\iota$. -/
@[expose] noncomputable def vertexIndicatorPoly {ι R : Type*} [Fintype ι] [CommRing R]
    (y : ι → Bool) : (ι → Bool) → R :=
  mobiusCoeff fun x ↦ if x = y then 1 else 0

lemma vertexIndicatorPoly_def {ι R : Type*} [Fintype ι] [CommRing R] (y : ι → Bool) :
    vertexIndicatorPoly (R := R) y = mobiusCoeff fun x ↦ if x = y then 1 else 0 := rfl

/-- Hypercube evaluation of `vertexIndicatorPoly y` at $x$ equals the Kronecker delta
$\delta_{x, y}$. -/
@[simp, grind =]
lemma evalCube_vertexIndicatorPoly {ι R : Type*} [Fintype ι] [CommRing R] (y x : ι → Bool) :
    evalCube (vertexIndicatorPoly (R := R) y) x = if x = y then 1 else 0 := by
  rw [vertexIndicatorPoly_def, evalCube_mobiusCoeff]

/-- Explicit coefficient formula for `vertexIndicatorPoly y` at $\alpha : \iota \to \mathrm{Bool}$:
$(-1)^{\|\alpha\|_0 - \|y\|_0}$ when $y \le \alpha$ and $0$ otherwise. -/
lemma vertexIndicatorPoly_apply {ι R : Type*} [Fintype ι] [CommRing R] (y α : ι → Bool)
    [Decidable (y ≤ α)] :
    vertexIndicatorPoly (R := R) y α =
      if y ≤ α then (-1 : R) ^ (monomialDeg α - monomialDeg y) else 0 := by
  classical
  rw [vertexIndicatorPoly_def, mobiusCoeff_def]
  split_ifs with hle
  · rw [Finset.sum_eq_single y]
    · simp
    · intro β _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hle⟩))
  · refine Finset.sum_eq_zero fun β hβ ↦ ?_
    have hne : β ≠ y := by rintro rfl; exact hle (Finset.mem_filter.mp hβ).2
    simp [hne]

/-- The two-variable parity polynomial $x_0 + x_1 - 2 x_0 x_1$ on `Fin 2 → Bool`, exhibiting an
interior saddle point at $(\tfrac{1}{2}, \tfrac{1}{2})$ while attaining its minimum $0$ and maximum
$1$ on $\{0, 1\}^2$. -/
@[expose] def paritySaddlePoly : (Fin 2 → Bool) → ℝ := fun α ↦
  match α 0, α 1 with
  | false, false => 0 | true, false => 1 | false, true => 1 | true, true => -2

lemma paritySaddlePoly_def (α : Fin 2 → Bool) :
    paritySaddlePoly α = match α 0, α 1 with
      | false, false => 0 | true, false => 1 | false, true => 1 | true, true => -2 := rfl

/-- Continuous evaluation of `paritySaddlePoly` at $x : \mathrm{Fin}\,2 \to \mathbb{R}$ equals
$x_0 + x_1 - 2 x_0 x_1$. -/
lemma evalReal_paritySaddlePoly (x : Fin 2 → ℝ) :
    evalReal paritySaddlePoly x = x 0 + x 1 - 2 * (x 0 * x 1) := by
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
      {fun _ ↦ false, unitExp 0, unitExp 1, fun _ ↦ true} := by
    ext α; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Bool.dichotomy (α 0) with h0 | h0 <;> rcases Bool.dichotomy (α 1) with h1 | h1
    · left; ext i; fin_cases i <;> assumption
    · right; right; left; ext i; fin_cases i <;> simp [unitExp_def, h0, h1]
    · right; left; ext i; fin_cases i <;> simp [unitExp_def, h0, h1]
    · right; right; right; ext i; fin_cases i <;> assumption
  have h01 : (fun _ : Fin 2 ↦ false) ∉ ({unitExp 0, unitExp 1, fun _ ↦ true} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by have := congr_fun h 0; simp at this,
      fun h ↦ by have := congr_fun h 1; simp at this,
      fun h ↦ by have := congr_fun h 0; simp at this⟩
  have h12 : unitExp (0 : Fin 2) ∉ ({unitExp 1, fun _ ↦ true} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by have := congr_fun h 0; simp [unitExp_def] at this,
      fun h ↦ by have := congr_fun h 1; simp [unitExp_def] at this⟩
  have h23 : unitExp (1 : Fin 2) ≠ fun _ ↦ true := fun h ↦ by
    have := congr_fun h 0; simp [unitExp_def] at this
  have hsupp_true : BooleanFunction.boolSupport (fun _ : Fin 2 ↦ true) = {0, 1} := by
    ext i; fin_cases i <;> simp
  rw [evalReal_eq_sum, huniv, Finset.sum_insert h01, Finset.sum_insert h12,
    Finset.sum_insert (by simp [h23]), Finset.sum_singleton,
    BooleanFunction.boolSupport_const_false, boolSupport_unitExp, boolSupport_unitExp, hsupp_true]
  simp only [Finset.prod_empty, Finset.prod_singleton,
    Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), paritySaddlePoly_def, unitExp_same,
    unitExp_of_ne (by decide : (1 : Fin 2) ≠ 0), unitExp_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

/-- At the interior point $(\tfrac{1}{2}, \tfrac{1}{2})$, `paritySaddlePoly` evaluates to
$\tfrac{1}{2}$. -/
lemma evalReal_paritySaddlePoly_half :
    evalReal paritySaddlePoly (fun _ ↦ (1 / 2 : ℝ)) = 1 / 2 := by
  rw [evalReal_paritySaddlePoly]; norm_num

/-- On $\{0, 1\}^2$, `paritySaddlePoly` attains minimum value $0$. -/
lemma isLeast_evalCube_paritySaddlePoly :
    IsLeast (Set.range (evalCube paritySaddlePoly)) 0 := by
  refine ⟨⟨fun _ ↦ false, by rw [← evalReal_toReal, evalReal_paritySaddlePoly]; norm_num⟩, ?_⟩
  rintro _ ⟨x, rfl⟩; rw [← evalReal_toReal, evalReal_paritySaddlePoly]
  rcases Bool.dichotomy (x 0) with h0 | h0 <;> rcases Bool.dichotomy (x 1) with h1 | h1 <;>
    norm_num [h0, h1]

/-- On $\{0, 1\}^2$, `paritySaddlePoly` attains maximum value $1$. -/
lemma isGreatest_evalCube_paritySaddlePoly :
    IsGreatest (Set.range (evalCube paritySaddlePoly)) 1 := by
  refine ⟨⟨unitExp 0, by
    rw [← evalReal_toReal, evalReal_paritySaddlePoly]
    norm_num [unitExp_same, unitExp_of_ne (by decide : (1 : Fin 2) ≠ 0)]⟩, ?_⟩
  rintro _ ⟨x, rfl⟩; rw [← evalReal_toReal, evalReal_paritySaddlePoly]
  rcases Bool.dichotomy (x 0) with h0 | h0 <;> rcases Bool.dichotomy (x 1) with h1 | h1 <;>
    norm_num [h0, h1]

/-! ### Purely Nonlinear Positively Signed Cone, Signed-Support Decomposition, and Separations -/

/-- Subadditivity bound $\deg(f + g) \le \max(\deg(f), \deg(g))$ for `polyDegree`. -/
lemma polyDegree_add_le {ι R : Type*} [Fintype ι] [AddZeroClass R] (f g : (ι → Bool) → R) :
    polyDegree (f + g) ≤ max (polyDegree f) (polyDegree g) := by
  rw [polyDegree_le_iff]
  intro α hlt
  simp [polyDegree_le_iff.mp (le_max_left _ _) α hlt,
    polyDegree_le_iff.mp (le_max_right _ _) α hlt]

/-- Continuous evaluation formula $a(x) = a_0 + \sum_{i \in \iota} a_{e^i} x_i$ for affine
pseudo-Boolean polynomials. -/
lemma IsAffinePoly.evalReal_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {a : (ι → Bool) → R} (ha : IsAffinePoly a) (x : ι → R) :
    evalReal a x = a (fun _ ↦ false) + ∑ i : ι, a (unitExp i) * x i := by
  rw [evalReal_eq_sum, (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun α : ι → Bool ↦ monomialDeg α ≤ 1)
    (fun α ↦ a α * ∏ i ∈ BooleanFunction.boolSupport α, x i)).symm]
  have hhigh : (∑ α ∈ Finset.univ.filter (fun α : ι → Bool ↦ ¬ monomialDeg α ≤ 1),
      a α * ∏ i ∈ BooleanFunction.boolSupport α, x i) = 0 :=
    Finset.sum_eq_zero fun α hα ↦ by
      rw [ha α (by have := (Finset.mem_filter.mp hα).2; omega), zero_mul]
  rw [hhigh, add_zero, (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun α : ι → Bool ↦ monomialDeg α ≤ 1)
    (fun α ↦ monomialDeg α = 0)
    (fun α ↦ a α * ∏ i ∈ BooleanFunction.boolSupport α, x i)).symm]
  congr 1
  · have hflt0 : (Finset.univ.filter fun α : ι → Bool ↦ monomialDeg α ≤ 1).filter
        (fun α ↦ monomialDeg α = 0) = {fun _ ↦ false} := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        monomialDeg_eq_zero_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ by subst h; simp⟩
    rw [hflt0, Finset.sum_singleton, BooleanFunction.boolSupport_const_false, Finset.prod_empty,
      mul_one]
  · have hflt1 : (Finset.univ.filter fun α : ι → Bool ↦ monomialDeg α ≤ 1).filter
        (fun α ↦ ¬ monomialDeg α = 0) = Finset.univ.image (unitExp (ι := ι)) := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨hle, hne0⟩ ↦ (mem_degSlice_one_one_iff_exists_unitExp.mp
        (mem_degSlice_iff.mpr ⟨by omega, hle⟩)).imp fun i hi ↦ hi.symm, ?_⟩
      rintro ⟨i, rfl⟩; simp
    rw [hflt1, Finset.sum_image]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [boolSupport_unitExp, Finset.prod_singleton]
    · intro i _ j _ hij; by_contra hne
      have := congr_fun hij i; rw [unitExp_same, unitExp_of_ne hne] at this
      exact Bool.noConfusion this

/-- **Purely Nonlinear Positively Signed (`IsPS`)**: all affine coefficients ($\|\alpha\|_0 \le 1$)
vanish and all nonlinear coefficients ($\|\alpha\|_0 \ge 2$) satisfy $0 \le f_\alpha$. -/
@[expose] def IsPS {ι R : Type*} [Fintype ι] [Zero R] [LE R] (f : (ι → Bool) → R) : Prop :=
  (∀ α : ι → Bool, monomialDeg α ≤ 1 → f α = 0) ∧ IsNPS f

lemma isPS_def {ι R : Type*} [Fintype ι] [Zero R] [LE R] (f : (ι → Bool) → R) :
    IsPS f = ((∀ α : ι → Bool, monomialDeg α ≤ 1 → f α = 0) ∧ IsNPS f) := rfl

@[grind =]
lemma isPS_iff {ι R : Type*} [Fintype ι] [Zero R] [LE R] {f : (ι → Bool) → R} :
    IsPS f ↔ (∀ α : ι → Bool, monomialDeg α ≤ 1 → f α = 0) ∧ IsNPS f := Iff.rfl

lemma IsPS.isNPS {ι R : Type*} [Fintype ι] [Zero R] [LE R] {f : (ι → Bool) → R}
    (hf : IsPS f) : IsNPS f := hf.2

lemma IsPS.eq_zero_of_monomialDeg_le_one {ι R : Type*} [Fintype ι] [Zero R] [LE R]
    {f : (ι → Bool) → R} (hf : IsPS f) {α : ι → Bool} (hα : monomialDeg α ≤ 1) : f α = 0 :=
  hf.1 α hα

/-- The zero polynomial satisfies `IsPS`. -/
lemma isPS_zero {ι R : Type*} [Fintype ι] [Zero R] [Preorder R] :
    IsPS (0 : (ι → Bool) → R) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ le_rfl⟩

/-- `PaperLib.Optimization.PseudoBoolean.IsPS` is closed under addition. -/
lemma IsPS.add {ι R : Type*} [Fintype ι] [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {f g : (ι → Bool) → R} (hf : IsPS f) (hg : IsPS g) : IsPS (f + g) :=
  ⟨fun α hα ↦ by simp [hf.1 α hα, hg.1 α hα], hf.2.add hg.2⟩

/-- `PaperLib.Optimization.PseudoBoolean.IsPS` is closed under multiplication by nonnegative
scalars. -/
lemma IsPS.smul_of_nonneg {ι S R : Type*} [Fintype ι] [Semiring S] [PartialOrder S]
    [AddCommMonoid R] [PartialOrder R] [Module S R] [PosSMulMono S R]
    {c : S} (hc : 0 ≤ c) {f : (ι → Bool) → R} (hf : IsPS f) : IsPS (c • f) :=
  ⟨fun α hα ↦ by simp [hf.1 α hα], hf.2.smul_of_nonneg hc⟩

/-- The cones `IsNNS` and `IsPS` intersect only at $0$: `IsNNS f ∧ IsPS f ↔ f = 0`. -/
lemma isNNS_and_isPS_iff {ι R : Type*} [Fintype ι] [Zero R] [PartialOrder R]
    {f : (ι → Bool) → R} : IsNNS f ∧ IsPS f ↔ f = 0 := by
  refine ⟨fun ⟨hnns, hps⟩ ↦ funext fun α ↦ ?_, ?_⟩
  · by_cases h1 : monomialDeg α ≤ 1
    · exact hps.1 α h1
    · exact le_antisymm (hnns α (by omega)) (hps.2 α (by omega))
  · rintro rfl; exact ⟨fun _ _ ↦ le_rfl, isPS_zero⟩

/-- Positive non-vacuity witness on `Fin 2`: there exists a nonzero polynomial satisfying `IsPS`. -/
lemma exists_isPS_ne_zero_fin_two : ∃ f : (Fin 2 → Bool) → ℝ, IsPS f ∧ f ≠ 0 := by
  refine ⟨fun α ↦ if α = (fun _ ↦ true) then 1 else 0, ⟨fun α hα ↦ ?_, fun α _ ↦ ?_⟩, ?_⟩
  · have hne : α ≠ fun _ ↦ true := by rintro rfl; simp at hα
    simp [hne]
  · dsimp only; split_ifs <;> norm_num
  · intro h0; have := congr_fun h0 (fun _ ↦ true); norm_num at this

/-- Negative witness on `Fin 2`: there exists a polynomial failing `IsPS`. -/
lemma exists_not_isPS_fin_two : ∃ f : (Fin 2 → Bool) → ℝ, ¬ IsPS f := by
  refine ⟨constPoly 1, fun h ↦ ?_⟩
  have h0 := h.1 (fun _ ↦ false) (by simp); simp at h0

/-- The canonical NNS component $f^{\mathrm{NNS}}$ of $f$, keeping affine coefficients
($\|\alpha\|_0 \le 1$) and truncating nonlinear coefficients ($\|\alpha\|_0 \ge 2$) via
$\min(f_\alpha, 0)$. -/
@[expose] def nnsPart {ι R : Type*} [Fintype ι] [Zero R] [LinearOrder R]
    (f : (ι → Bool) → R) : (ι → Bool) → R :=
  fun α ↦ if monomialDeg α ≤ 1 then f α else min (f α) 0

lemma nnsPart_def {ι R : Type*} [Fintype ι] [Zero R] [LinearOrder R] (f : (ι → Bool) → R) :
    nnsPart f = fun α ↦ if monomialDeg α ≤ 1 then f α else min (f α) 0 := rfl

@[simp, grind =]
lemma nnsPart_apply {ι R : Type*} [Fintype ι] [Zero R] [LinearOrder R]
    (f : (ι → Bool) → R) (α : ι → Bool) :
    nnsPart f α = if monomialDeg α ≤ 1 then f α else min (f α) 0 := rfl

/-- The canonical PS component $f^{\mathrm{PS}}$ of $f$, setting affine coefficients
($\|\alpha\|_0 \le 1$) to $0$ and truncating nonlinear coefficients ($\|\alpha\|_0 \ge 2$) via
$\max(f_\alpha, 0)$. -/
@[expose] def psPart {ι R : Type*} [Fintype ι] [Zero R] [LinearOrder R]
    (f : (ι → Bool) → R) : (ι → Bool) → R :=
  fun α ↦ if monomialDeg α ≤ 1 then 0 else max (f α) 0

lemma psPart_def {ι R : Type*} [Fintype ι] [Zero R] [LinearOrder R] (f : (ι → Bool) → R) :
    psPart f = fun α ↦ if monomialDeg α ≤ 1 then 0 else max (f α) 0 := rfl

@[simp, grind =]
lemma psPart_apply {ι R : Type*} [Fintype ι] [Zero R] [LinearOrder R]
    (f : (ι → Bool) → R) (α : ι → Bool) :
    psPart f α = if monomialDeg α ≤ 1 then 0 else max (f α) 0 := rfl

/-- For every $f$, `nnsPart f` satisfies `IsNNS`. -/
lemma isNNS_nnsPart {ι R : Type*} [Fintype ι] [Zero R] [LinearOrder R] (f : (ι → Bool) → R) :
    IsNNS (nnsPart f) := fun α hα ↦ by simp [show ¬ monomialDeg α ≤ 1 by omega]

/-- For every $f$, `psPart f` satisfies `IsPS`. -/
lemma isPS_psPart {ι R : Type*} [Fintype ι] [Zero R] [LinearOrder R] (f : (ι → Bool) → R) :
    IsPS (psPart f) :=
  ⟨fun α hα ↦ by simp [hα], fun α hα ↦ by simp [show ¬ monomialDeg α ≤ 1 by omega]⟩

/-- **Signed-Support Decomposition**: `nnsPart f + psPart f = f`. -/
@[simp, grind =]
theorem nnsPart_add_psPart {ι R : Type*} [Fintype ι] [AddCommMonoid R] [LinearOrder R]
    (f : (ι → Bool) → R) : nnsPart f + psPart f = f := by
  ext α; change nnsPart f α + psPart f α = f α
  by_cases h1 : monomialDeg α ≤ 1
  · simp [h1]
  · simp only [nnsPart_apply, psPart_apply, h1, ↓reduceIte]
    rcases le_total (f α) 0 with hle | hge
    · rw [min_eq_left hle, max_eq_right hle, add_zero]
    · rw [min_eq_right hge, max_eq_left hge, zero_add]

/-- The monomial supports of `nnsPart f` and `psPart f` are disjoint at every exponent $\alpha$. -/
lemma nnsPart_eq_zero_or_psPart_eq_zero {ι R : Type*} [Fintype ι] [Zero R] [LinearOrder R]
    (f : (ι → Bool) → R) (α : ι → Bool) :
    nnsPart f α = 0 ∨ psPart f α = 0 := by
  by_cases h1 : monomialDeg α ≤ 1
  · right; simp [h1]
  · simp only [nnsPart_apply, psPart_apply, h1, ↓reduceIte]
    rcases le_total (f α) 0 with hle | hge
    · right; exact max_eq_right hle
    · left; exact min_eq_right hge

/-- **Uniqueness of Disjoint-Support NNS + PS Decomposition**: if $f = u + v$ with `IsNNS u`,
`IsPS v`, and $\forall \alpha,\ u_\alpha = 0 \lor v_\alpha = 0$, then $u = \mathrm{nnsPart}\,f$ and
$v = \mathrm{psPart}\,f$. -/
theorem eq_nnsPart_and_eq_psPart_of_add {ι R : Type*} [Fintype ι] [AddCommMonoid R] [LinearOrder R]
    {f u v : (ι → Bool) → R} (hf : f = u + v) (hu : IsNNS u) (hv : IsPS v)
    (hdisj : ∀ α : ι → Bool, u α = 0 ∨ v α = 0) :
    u = nnsPart f ∧ v = psPart f := by
  subst hf
  have hpair : ∀ α : ι → Bool, u α = nnsPart (u + v) α ∧ v α = psPart (u + v) α := fun α ↦ by
    by_cases h1 : monomialDeg α ≤ 1
    · simp [h1, hv.1 α h1]
    · have h2 : 2 ≤ monomialDeg α := by omega
      simp only [nnsPart_apply, psPart_apply, h1, ↓reduceIte, Pi.add_apply]
      rcases hdisj α with hu0 | hv0
      · rw [hu0, zero_add, min_eq_right (hv.2 α h2), max_eq_left (hv.2 α h2)]; exact ⟨rfl, rfl⟩
      · rw [hv0, add_zero, min_eq_left (hu α h2), max_eq_right (hu α h2)]; exact ⟨rfl, rfl⟩
  exact ⟨funext fun α ↦ (hpair α).1, funext fun α ↦ (hpair α).2⟩

/-- **Pointedness of `binaryNonnegCone`**: if both $f$ and $-f$ lie in `binaryNonnegCone ι`, then
$f = 0$. -/
theorem eq_zero_of_mem_binaryNonnegCone_of_neg_mem {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → ℝ} (hf : f ∈ binaryNonnegCone ι) (hneg : -f ∈ binaryNonnegCone ι) :
    f = 0 :=
  evalCube_inj <| funext fun x ↦ by
    have h1 : 0 ≤ evalCube f x := hf x
    have h2 : 0 ≤ evalCube (-f) x := hneg x
    rw [evalCube_neg] at h2; rw [evalCube_zero]; linarith

private lemma monomialDeg_sup_unitExp_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    BooleanFunction.boolSupport (unitExp i ⊔ unitExp j) = {i, j} ∧
      monomialDeg (unitExp i ⊔ unitExp j) = 2 := by
  have hsupp : BooleanFunction.boolSupport (unitExp i ⊔ unitExp j) = {i, j} := by
    ext k; simp [Bool.or_eq_true, unitExp_def]
  exact ⟨hsupp, by rw [monomialDeg_def, hsupp, Finset.card_pair hij]⟩

private lemma evalReal_ite_eq_prod {ι : Type*} [Fintype ι] (β : ι → Bool) (x : ι → ℝ) :
    evalReal (fun α ↦ if α = β then (1 : ℝ) else 0) x =
      ∏ k ∈ BooleanFunction.boolSupport β, x k := by
  classical
  rw [evalReal_eq_sum, Finset.sum_eq_single β]
  · simp
  · intro α _ hne; simp [hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ β))

/-- Strict cone separation $-x_i x_j \in \mathsf{NNS}_\iota(\mathbb{R}) \setminus
\mathsf{BN}_\iota$ of degree $2$ for any pair of distinct coordinates $i \ne j$. -/
theorem exists_isNNS_and_notMem_binaryNonnegCone_of_ne {ι : Type*} [Fintype ι] {i j : ι}
    (hij : i ≠ j) :
    ∃ f : (ι → Bool) → ℝ, polyDegree f = 2 ∧ IsNNS f ∧ f ∉ binaryNonnegCone ι := by
  classical
  obtain ⟨-, hdeg_ij⟩ := monomialDeg_sup_unitExp_of_ne hij
  let f : (ι → Bool) → ℝ := fun α ↦ if α = unitExp i ⊔ unitExp j then -1 else 0
  have hdeg : polyDegree f = 2 := le_antisymm
    (polyDegree_le_iff.mpr fun α hlt ↦ by
      have hne : α ≠ unitExp i ⊔ unitExp j := by rintro rfl; omega
      simp [f, hne])
    (hdeg_ij ▸ monomialDeg_le_polyDegree_of_ne_zero (by simp [f]))
  refine ⟨f, hdeg, fun α _ ↦ by dsimp only [f]; split_ifs <;> norm_num, fun hbn ↦ ?_⟩
  have hval : evalCube f (unitExp i ⊔ unitExp j) = -1 := by
    rw [evalCube_def, Finset.sum_eq_single (unitExp i ⊔ unitExp j)]
    · simp [f]
    · intro α _ hne; simp [f, hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩))
  linarith [hbn (unitExp i ⊔ unitExp j)]

/-- Strict cone separation on `Fin 2`: $-x_0 x_1 \in \mathsf{NNS} \setminus \mathsf{BN}$. -/
lemma exists_isNNS_and_notMem_binaryNonnegCone_fin_two :
    ∃ f : (Fin 2 → Bool) → ℝ, polyDegree f = 2 ∧ IsNNS f ∧ f ∉ binaryNonnegCone (Fin 2) :=
  exists_isNNS_and_notMem_binaryNonnegCone_of_ne (by decide : (0 : Fin 2) ≠ 1)

/-- Strict cone separation $(1 - x_i)(1 - x_j) = 1 - x_i - x_j + x_i x_j \in
(\mathsf{BN}_\iota \cap \mathsf{NPS}_\iota(\mathbb{R})) \setminus \mathsf{NNS}_\iota(\mathbb{R})$
for any distinct coordinates $i \ne j$. -/
theorem exists_mem_binaryNonnegCone_and_isNPS_and_not_isNNS_of_ne {ι : Type*} [Fintype ι]
    {i j : ι} (hij : i ≠ j) :
    ∃ f : (ι → Bool) → ℝ, f ∈ binaryNonnegCone ι ∧ IsNPS f ∧ ¬ IsNNS f := by
  classical
  obtain ⟨hsupp_ij, hdeg_ij⟩ := monomialDeg_sup_unitExp_of_ne hij
  let f : (ι → Bool) → ℝ := constPoly 1 - (fun α ↦ if α = unitExp i then 1 else 0) -
    (fun α ↦ if α = unitExp j then 1 else 0) + fun α ↦ if α = unitExp i ⊔ unitExp j then 1 else 0
  have hf_eval : ∀ x : ι → ℝ, evalReal f x = (1 - x i) * (1 - x j) := fun x ↦ by
    simp only [f, evalReal_add, evalReal_sub, evalReal_constPoly, evalReal_ite_eq_prod,
      boolSupport_unitExp, hsupp_ij, Finset.prod_singleton, Finset.prod_pair hij]; ring
  refine ⟨f, ?_, fun α hα ↦ ?_, fun hnns ↦ ?_⟩
  · rw [mem_binaryNonnegCone_iff]; intro x; rw [← evalReal_toReal, hf_eval]
    exact mul_nonneg (sub_nonneg.mpr (Bool.toReal_le_one (x i)))
      (sub_nonneg.mpr (Bool.toReal_le_one (x j)))
  · have h0 : constPoly (1 : ℝ) α = 0 := constPoly_of_monomialDeg_pos 1 (by omega)
    have hni : α ≠ unitExp i := by rintro rfl; rw [monomialDeg_unitExp] at hα; omega
    have hnj : α ≠ unitExp j := by rintro rfl; rw [monomialDeg_unitExp] at hα; omega
    simp only [f, Pi.add_apply, Pi.sub_apply, h0, hni, hnj, ↓reduceIte, sub_zero, zero_add]
    split_ifs <;> norm_num
  · have hle := hnns (unitExp i ⊔ unitExp j) (by omega)
    have h0 : constPoly (1 : ℝ) (unitExp i ⊔ unitExp j) = 0 :=
      constPoly_of_monomialDeg_pos 1 (by omega)
    have hni : unitExp i ⊔ unitExp j ≠ unitExp i := fun h ↦ by
      have := congr_arg monomialDeg h; rw [hdeg_ij, monomialDeg_unitExp] at this; omega
    have hnj : unitExp i ⊔ unitExp j ≠ unitExp j := fun h ↦ by
      have := congr_arg monomialDeg h; rw [hdeg_ij, monomialDeg_unitExp] at this; omega
    simp only [f, Pi.add_apply, Pi.sub_apply, h0, hni, hnj, ↓reduceIte] at hle; linarith

/-- Strict cone separation on `Fin 2`: $(1 - x_0)(1 - x_1) \in (\mathsf{BN} \cap \mathsf{NPS})
\setminus \mathsf{NNS}$. -/
lemma exists_mem_binaryNonnegCone_and_isNPS_and_not_isNNS_fin_two :
    ∃ f : (Fin 2 → Bool) → ℝ, f ∈ binaryNonnegCone (Fin 2) ∧ IsNPS f ∧ ¬ IsNNS f :=
  exists_mem_binaryNonnegCone_and_isNPS_and_not_isNNS_of_ne (by decide : (0 : Fin 2) ≠ 1)

/-- Strict cone separation $1 - x_i x_j \in (\mathsf{BN}_\iota \cap \mathsf{NNS}_\iota(\mathbb{R}))
\setminus \mathsf{NPS}_\iota(\mathbb{R})$ taking value $-3 < 0$ at $(2, \dots, 2)$ for any distinct
coordinates $i \ne j$. -/
theorem exists_mem_binaryNonnegCone_and_isNNS_and_not_isNPS_of_ne {ι : Type*} [Fintype ι]
    {i j : ι} (hij : i ≠ j) :
    ∃ f : (ι → Bool) → ℝ,
      f ∈ binaryNonnegCone ι ∧ IsNNS f ∧ ¬ IsNPS f ∧ evalReal f (fun _ ↦ 2) = -3 := by
  classical
  obtain ⟨hsupp_ij, hdeg_ij⟩ := monomialDeg_sup_unitExp_of_ne hij
  let f : (ι → Bool) → ℝ := constPoly 1 - fun α ↦ if α = unitExp i ⊔ unitExp j then 1 else 0
  have hf_eval : ∀ x : ι → ℝ, evalReal f x = 1 - x i * x j := fun x ↦ by
    rw [evalReal_sub, evalReal_constPoly, evalReal_ite_eq_prod, hsupp_ij, Finset.prod_pair hij]
  refine ⟨f, ?_, fun α hα ↦ ?_, fun hnps ↦ ?_, by rw [hf_eval]; norm_num⟩
  · rw [mem_binaryNonnegCone_iff]; intro x; rw [← evalReal_toReal, hf_eval]
    cases x i <;> cases x j <;> norm_num
  · have h0 : constPoly (1 : ℝ) α = 0 := constPoly_of_monomialDeg_pos 1 (by omega)
    simp only [f, Pi.sub_apply, h0, zero_sub]; split_ifs <;> norm_num
  · have hge := hnps (unitExp i ⊔ unitExp j) (by omega)
    have h0 : constPoly (1 : ℝ) (unitExp i ⊔ unitExp j) = 0 :=
      constPoly_of_monomialDeg_pos 1 (by omega)
    simp only [f, Pi.sub_apply, h0, ↓reduceIte] at hge; linarith

/-- Strict cone separation on `Fin 2`: $1 - x_0 x_1 \in (\mathsf{BN} \cap \mathsf{NNS}) \setminus
\mathsf{NPS}$ taking value $-3$ at $(2, 2)$. -/
lemma exists_mem_binaryNonnegCone_and_isNNS_and_not_isNPS_fin_two :
    ∃ f : (Fin 2 → Bool) → ℝ,
      f ∈ binaryNonnegCone (Fin 2) ∧ IsNNS f ∧ ¬ IsNPS f ∧ evalReal f (fun _ ↦ 2) = -3 :=
  exists_mem_binaryNonnegCone_and_isNNS_and_not_isNPS_of_ne (by decide : (0 : Fin 2) ≠ 1)

/-! ### Dual Basis, Extreme Rays, Interior, Dual Cone, and Multilinear-Polytope BPO -/

section InteriorAndEvalInd

variable {ι : Type*} [Fintype ι]

/-- The principal-downset indicator vector $\chi_{\le x} \in \mathbb{R}^{\{0,1\}^\iota}$, equal to
$1$ when $\alpha \le x$ and $0$ otherwise. -/
@[expose] noncomputable def evalIndVec (x : ι → Bool) : (ι → Bool) → ℝ := by
  classical exact fun α ↦ if α ≤ x then 1 else 0

lemma evalIndVec_def (x : ι → Bool) :
    evalIndVec x = by classical exact fun α ↦ if α ≤ x then 1 else 0 := rfl

@[simp, grind =]
lemma evalIndVec_apply (x α : ι → Bool) [Decidable (α ≤ x)] :
    evalIndVec x α = if α ≤ x then 1 else 0 := by
  rw [evalIndVec_def]; dsimp only; split_ifs <;> rfl

/-- At the bottom exponent `fun _ ↦ false`, `evalIndVec x` equals $1$. -/
lemma evalIndVec_const_false (x : ι → Bool) : evalIndVec x (fun _ ↦ false) = 1 := by
  classical
  have hle : (fun _ : ι ↦ false) ≤ x := fun _ ↦ Bool.false_le _
  simp [hle]

/-- **Topological Interior of `binaryNonnegCone`**: $\mathrm{int}(\mathsf{BN}_\iota)$ consists
precisely of multilinear polynomials strictly positive at every vertex of $\{0, 1\}^\iota$. -/
theorem interior_binaryNonnegCone :
    interior (binaryNonnegCone ι : Set ((ι → Bool) → ℝ)) =
      {f : (ι → Bool) → ℝ | ∀ x : ι → Bool, 0 < evalCube f x} := by
  have hcont_eval : ∀ x : ι → Bool, Continuous (fun f : (ι → Bool) → ℝ ↦ evalCube f x) := by
    intro x
    classical
    simp only [evalCube_def]
    exact continuous_sum_finset _ _ fun α _ ↦ continuous_apply α
  have hopen : IsOpen {f : (ι → Bool) → ℝ | ∀ x : ι → Bool, 0 < evalCube f x} := by
    have hset : {f : (ι → Bool) → ℝ | ∀ x : ι → Bool, 0 < evalCube f x} =
        ⋂ x : ι → Bool, (fun f ↦ evalCube f x) ⁻¹' Set.Ioi 0 := by ext f; simp
    rw [hset]; exact isOpen_iInter_of_finite fun x ↦ isOpen_Ioi.preimage (hcont_eval x)
  apply Set.Subset.antisymm
  · intro f hf x
    have hcont_const : Continuous (fun t : ℝ ↦ f - constPoly t) := by
      refine continuous_const.sub (continuous_pi fun α ↦ ?_)
      by_cases h0 : monomialDeg α = 0
      · have hfun : (fun t : ℝ ↦ constPoly t α) = id := by ext t; simp [constPoly_def, h0]
        rw [hfun]; exact continuous_id
      · have hfun : (fun t : ℝ ↦ constPoly t α) = fun _ ↦ 0 := by ext t; simp [constPoly_def, h0]
        rw [hfun]; exact continuous_const
    have hmem0 : (0 : ℝ) ∈ (fun t : ℝ ↦ f - constPoly t) ⁻¹'
        interior (binaryNonnegCone ι : Set ((ι → Bool) → ℝ)) := by simpa using hf
    obtain ⟨a, b, hab0, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((isOpen_interior.preimage hcont_const).mem_nhds hmem0)
    have hf_half : f - constPoly (b / 2) ∈ binaryNonnegCone ι :=
      interior_subset (hsub ⟨by linarith [hab0.1, hab0.2], by linarith [hab0.2]⟩)
    have hle : 0 ≤ evalCube (f - constPoly (b / 2)) x := hf_half x
    rw [evalCube_sub, evalCube_constPoly] at hle
    linarith [hab0.2]
  · exact interior_maximal (fun f hf x ↦ (hf x).le) hopen

/-- The constant polynomial `constPoly 1` ($\delta_0$) lies in the interior of
`binaryNonnegCone ι`. -/
lemma constPoly_one_mem_interior_binaryNonnegCone :
    constPoly (1 : ℝ) ∈ interior (binaryNonnegCone ι : Set ((ι → Bool) → ℝ)) := by
  rw [interior_binaryNonnegCone]; intro x; simp

lemma vertexIndicatorPoly_mem_binaryNonnegCone (x : ι → Bool) :
    vertexIndicatorPoly x ∈ binaryNonnegCone ι := by
  rw [mem_binaryNonnegCone_iff]; intro z; rw [evalCube_vertexIndicatorPoly]; split_ifs <;> norm_num

/-- Constant-shift equivariance $\nu^\star(f + a \cdot \delta_0) = \nu^\star(f) + a$ of
`bpoMinVal`. -/
lemma bpoMinVal_add_constPoly (f : (ι → Bool) → ℝ) (a : ℝ) :
    bpoMinVal (f + constPoly a) = bpoMinVal f + a := by
  refine le_antisymm ?_ (le_bpoMinVal_iff.mpr fun x ↦ ?_)
  · obtain ⟨x, hx⟩ := exists_evalCube_eq_bpoMinVal f
    have hle := bpoMinVal_le_evalCube (f + constPoly a) x
    rw [evalCube_add, evalCube_constPoly, hx] at hle; exact hle
  · rw [evalCube_add, evalCube_constPoly]; linarith [bpoMinVal_le_evalCube f x]

/-- Superadditivity $\nu^\star(f) + \nu^\star(g) \le \nu^\star(f + g)$ of `bpoMinVal`. -/
lemma bpoMinVal_add_ge (f g : (ι → Bool) → ℝ) :
    bpoMinVal f + bpoMinVal g ≤ bpoMinVal (f + g) :=
  le_bpoMinVal_iff.mpr fun x ↦ by
    rw [evalCube_add]; exact add_le_add (bpoMinVal_le_evalCube f x) (bpoMinVal_le_evalCube g x)

/-- Nonnegative positive homogeneity $\nu^\star(c \cdot f) = c\,\nu^\star(f)$ ($c \ge 0$) of
`bpoMinVal`. -/
lemma bpoMinVal_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (f : (ι → Bool) → ℝ) :
    bpoMinVal (c • f) = c * bpoMinVal f := by
  refine le_antisymm ?_ (le_bpoMinVal_iff.mpr fun x ↦ ?_)
  · obtain ⟨x, hx⟩ := exists_evalCube_eq_bpoMinVal f
    have hle := bpoMinVal_le_evalCube (c • f) x
    rw [evalCube_smul, hx] at hle; exact hle
  · rw [evalCube_smul]; exact mul_le_mul_of_nonneg_left (bpoMinVal_le_evalCube f x) hc

/-- Membership in `binaryNonnegCone ι` holds if and only if `0 ≤ bpoMinVal f`. -/
lemma mem_binaryNonnegCone_iff_bpoMinVal_nonneg {f : (ι → Bool) → ℝ} :
    f ∈ binaryNonnegCone ι ↔ 0 ≤ bpoMinVal f := by
  rw [le_bpoMinVal_iff_sub_constPoly_mem_binaryNonnegCone, constPoly_zero, sub_zero]

end InteriorAndEvalInd

section DotProductDuality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Dot-product representation $\langle \chi_{\le x}, f \rangle = f(x)$ of hypercube evaluation. -/
@[simp, grind =]
lemma evalIndVec_dotProduct (x : ι → Bool) (f : (ι → Bool) → ℝ) :
    evalIndVec x ⬝ᵥ f = evalCube f x := by
  classical
  change (∑ α : ι → Bool, evalIndVec x α * f α) = evalCube f x
  rw [evalCube_eq_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun α _ ↦ by by_cases h : α ≤ x <;> simp [h]

@[simp, grind =]
lemma dotProduct_evalIndVec (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f ⬝ᵥ evalIndVec x = evalCube f x := by
  rw [dotProduct_comm, evalIndVec_dotProduct]

/-- Biorthogonality $\langle \chi_{\le x}, f^{(y)} \rangle = \delta_{x, y}$ between `evalIndVec`
and `vertexIndicatorPoly`. -/
lemma evalIndVec_dotProduct_vertexIndicatorPoly (x y : ι → Bool) :
    evalIndVec x ⬝ᵥ vertexIndicatorPoly y = if x = y then 1 else 0 := by
  rw [evalIndVec_dotProduct, evalCube_vertexIndicatorPoly]

/-- Lagrange basis expansion $f = \sum_{x \in \{0,1\}^\iota} f(x)\,f^{(x)}$ of every multilinear
pseudo-Boolean polynomial. -/
theorem eq_sum_evalCube_smul_vertexIndicatorPoly {R : Type*} [CommRing R]
    (f : (ι → Bool) → R) :
    f = ∑ x : ι → Bool, evalCube f x • vertexIndicatorPoly x := by
  refine evalCube_inj <| funext fun z ↦ ?_
  change evalCube f z = evalCubeLinearMap z (∑ x : ι → Bool, evalCube f x • vertexIndicatorPoly x)
  rw [map_sum]
  simp only [evalCubeLinearMap_apply, evalCube_smul, evalCube_vertexIndicatorPoly, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single z]
  · simp
  · intro x _ hxz; simp [hxz.symm]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ z))

/-- Dual basis expansion $y = \sum_{x \in \{0,1\}^\iota} \langle y, f^{(x)} \rangle\,\chi_{\le x}$
of every functional vector $y : (\iota \to \mathrm{Bool}) \to \mathbb{R}$. -/
theorem eq_sum_dotProduct_vertexIndicatorPoly_smul_evalIndVec (y : (ι → Bool) → ℝ) :
    y = ∑ x : ι → Bool, (y ⬝ᵥ vertexIndicatorPoly x) • evalIndVec x := by
  ext α
  let eα : (ι → Bool) → ℝ := fun β ↦ if β = α then 1 else 0
  have hdot : ∀ u : (ι → Bool) → ℝ, u ⬝ᵥ eα = u α := fun u ↦ by
    change (∑ β : ι → Bool, u β * eα β) = u α
    rw [Finset.sum_eq_single α]
    · simp [eα]
    · intro β _ hne; simp [eα, hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ α))
  rw [← hdot y, ← hdot (∑ x, (y ⬝ᵥ vertexIndicatorPoly x) • evalIndVec x), sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, evalIndVec_dotProduct]
  conv_lhs => rw [eq_sum_evalCube_smul_vertexIndicatorPoly eα]
  rw [dotProduct_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [dotProduct_smul, smul_eq_mul, mul_comm]

/-- **Simplicial Ray Representation of `binaryNonnegCone`**: $f \in \mathsf{BN}_\iota$ if and only
if $f = \sum_{x \in \{0,1\}^\iota} c_x f^{(x)}$ for nonnegative weights $c_x \ge 0$. -/
theorem mem_binaryNonnegCone_iff_exists_nonneg_smul_vertexIndicatorPoly {f : (ι → Bool) → ℝ} :
    f ∈ binaryNonnegCone ι ↔
      ∃ c : (ι → Bool) → ℝ, (∀ x, 0 ≤ c x) ∧
        f = ∑ x : ι → Bool, c x • vertexIndicatorPoly x := by
  refine ⟨fun hf ↦ ⟨evalCube f, hf, eq_sum_evalCube_smul_vertexIndicatorPoly f⟩, ?_⟩
  rintro ⟨c, hc, rfl⟩
  rw [mem_binaryNonnegCone_iff, isBinaryNonneg_iff]
  intro z
  change 0 ≤ evalCubeLinearMap z (∑ x : ι → Bool, c x • vertexIndicatorPoly x)
  rw [map_sum]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  rw [evalCubeLinearMap_apply, evalCube_smul]
  exact mul_nonneg (hc x) (vertexIndicatorPoly_mem_binaryNonnegCone x z)

/-- **Dual Cone of `binaryNonnegCone`**: the dual cone $\{y \mid \forall f \in \mathsf{BN}_\iota,\
0 \le y \cdot f\}$ equals the conic hull of $\{\chi_{\le x} : x \in \{0, 1\}^\iota\}$. -/
theorem setOf_forall_mem_binaryNonnegCone_dotProduct_nonneg :
    {y : (ι → Bool) → ℝ | ∀ f ∈ binaryNonnegCone ι, 0 ≤ y ⬝ᵥ f} =
      {y : (ι → Bool) → ℝ | ∃ c : (ι → Bool) → ℝ, (∀ x, 0 ≤ c x) ∧
        y = ∑ x : ι → Bool, c x • evalIndVec x} := by
  ext y; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hy ↦ ⟨fun x ↦ y ⬝ᵥ vertexIndicatorPoly x,
    fun x ↦ hy _ (vertexIndicatorPoly_mem_binaryNonnegCone x),
    eq_sum_dotProduct_vertexIndicatorPoly_smul_evalIndVec y⟩, ?_⟩
  rintro ⟨c, hc, rfl⟩ f hf
  rw [sum_dotProduct]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  rw [smul_dotProduct, smul_eq_mul, evalIndVec_dotProduct]
  exact mul_nonneg (hc x) (hf x)

/-- The unit-constant affine slice of the dual cone $\mathsf{BN}_\iota^\ast$ equals the multilinear
polytope $\mathrm{conv}\{\chi_{\le x} : x \in \{0, 1\}^\iota\}$. -/
theorem setOf_dual_binaryNonnegCone_and_constPoly_one_eq_convexHull :
    {y : (ι → Bool) → ℝ |
        (∀ f ∈ binaryNonnegCone ι, 0 ≤ y ⬝ᵥ f) ∧ y ⬝ᵥ constPoly 1 = 1} =
      convexHull ℝ (Set.range (evalIndVec (ι := ι))) := by
  apply Set.Subset.antisymm
  · rintro y ⟨hy_dual, hy_one⟩
    have hy_cone : y ∈ {z : (ι → Bool) → ℝ | ∃ c : (ι → Bool) → ℝ, (∀ x, 0 ≤ c x) ∧
        z = ∑ x : ι → Bool, c x • evalIndVec x} := by
      rwa [← setOf_forall_mem_binaryNonnegCone_dotProduct_nonneg]
    obtain ⟨c, hc, rfl⟩ := hy_cone
    have hsum : ∑ x : ι → Bool, c x = 1 := by
      have h1 := hy_one; rw [sum_dotProduct] at h1
      simpa only [smul_dotProduct, smul_eq_mul, evalIndVec_dotProduct, evalCube_constPoly,
        mul_one] using h1
    have hcm : Finset.univ.centerMass c (evalIndVec (ι := ι)) =
        ∑ x : ι → Bool, c x • evalIndVec x := by
      rw [Finset.centerMass, hsum, inv_one, one_smul]
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull Finset.univ (fun x _ ↦ hc x) (by linarith)
      fun x _ ↦ ⟨x, rfl⟩
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨fun f hf ↦ by rw [evalIndVec_dotProduct]; exact hf x, by simp⟩
    · intro y₁ ⟨h₁, hc₁⟩ y₂ ⟨h₂, hc₂⟩ a b ha hb hab
      refine ⟨fun f hf ↦ ?_, ?_⟩
      · rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (h₁ f hf)) (mul_nonneg hb (h₂ f hf))
      · rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hc₁, hc₂]
        linarith

/-- **Multilinear-Polytope Attainment of BPO**: `bpoMinVal f` is the minimum of the linear
objective $y \mapsto y \cdot f$ over $\mathrm{conv}\{\chi_{\le x} : x \in \{0, 1\}^\iota\}$. -/
theorem isLeast_dotProduct_convexHull_evalIndVec (f : (ι → Bool) → ℝ) :
    IsLeast ((fun y ↦ y ⬝ᵥ f) '' convexHull ℝ (Set.range (evalIndVec (ι := ι))))
      (bpoMinVal f) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_evalCube_eq_bpoMinVal f
    exact ⟨evalIndVec x, subset_convexHull ℝ _ ⟨x, rfl⟩,
      by dsimp only; rw [evalIndVec_dotProduct, hx]⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hsub : convexHull ℝ (Set.range (evalIndVec (ι := ι))) ⊆
        {z : (ι → Bool) → ℝ | bpoMinVal f ≤ z ⬝ᵥ f} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨x, rfl⟩
        rw [Set.mem_ofPred_eq, evalIndVec_dotProduct]
        exact bpoMinVal_le_evalCube f x
      · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        rw [Set.mem_ofPred_eq, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
          smul_eq_mul]
        have h1 : bpoMinVal f ≤ z₁ ⬝ᵥ f := hz₁
        have h2 : bpoMinVal f ≤ z₂ ⬝ᵥ f := hz₂
        calc
          bpoMinVal f = (a + b) * bpoMinVal f := by rw [hab, one_mul]
          _ = a * bpoMinVal f + b * bpoMinVal f := add_mul a b _
          _ ≤ a * (z₁ ⬝ᵥ f) + b * (z₂ ⬝ᵥ f) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    exact hsub hy

end DotProductDuality

/-! ### Monomial Variable-Selector Linear Overestimation of `IsPS` Polynomials -/

/-- A map $\tau : (\iota \to \mathrm{Bool}) \to \iota$ is a **monomial variable selector** for $f$
if $\tau(\alpha) \in S(\alpha)$ whenever $f_\alpha \ne 0$. -/
@[expose] def IsPolyVarSelector {ι R : Type*} [Fintype ι] [Zero R]
    (f : (ι → Bool) → R) (τ : (ι → Bool) → ι) : Prop :=
  ∀ α : ι → Bool, f α ≠ 0 → τ α ∈ BooleanFunction.boolSupport α

lemma isPolyVarSelector_def {ι R : Type*} [Fintype ι] [Zero R]
    (f : (ι → Bool) → R) (τ : (ι → Bool) → ι) :
    IsPolyVarSelector f τ = ∀ α : ι → Bool, f α ≠ 0 → τ α ∈ BooleanFunction.boolSupport α := rfl

@[grind =]
lemma isPolyVarSelector_iff {ι R : Type*} [Fintype ι] [Zero R]
    {f : (ι → Bool) → R} {τ : (ι → Bool) → ι} :
    IsPolyVarSelector f τ ↔ ∀ α : ι → Bool, f α ≠ 0 → τ α ∈ BooleanFunction.boolSupport α :=
  Iff.rfl

/-- Positive non-vacuity witness on `Fin 2` satisfying `IsPolyVarSelector`. -/
lemma exists_isPolyVarSelector_fin_two :
    ∃ (f : (Fin 2 → Bool) → ℝ) (τ : (Fin 2 → Bool) → Fin 2), f ≠ 0 ∧ IsPolyVarSelector f τ := by
  refine ⟨fun α ↦ if α = fun _ ↦ true then 1 else 0, fun _ ↦ 0, ?_, fun α hne ↦ ?_⟩
  · intro h0; have := congr_fun h0 (fun _ ↦ true); norm_num at this
  · have hα : α = fun _ ↦ true := by by_contra h; simp [h] at hne
    subst hα; simp

/-- Negative witness on `Fin 2` failing `IsPolyVarSelector`. -/
lemma exists_not_isPolyVarSelector_fin_two :
    ∃ (f : (Fin 2 → Bool) → ℝ) (τ : (Fin 2 → Bool) → Fin 2), ¬ IsPolyVarSelector f τ := by
  refine ⟨constPoly 1, fun _ ↦ 0, fun h ↦ ?_⟩
  have hmem := h (fun _ ↦ false) (by simp); simp at hmem

/-- Over a nonempty finite index set $\iota$, every `IsPS` polynomial admits at least one monomial
variable selector. -/
lemma exists_isPolyVarSelector_of_isPS {ι R : Type*} [Fintype ι] [Nonempty ι] [Zero R] [LE R]
    {f : (ι → Bool) → R} (hf : IsPS f) :
    ∃ τ : (ι → Bool) → ι, IsPolyVarSelector f τ := by
  classical
  have hne_supp : ∀ α : ι → Bool, f α ≠ 0 → (BooleanFunction.boolSupport α).Nonempty := by
    intro α hfα
    have hnot1 : ¬ monomialDeg α ≤ 1 := fun h1 ↦ hfα (hf.1 α h1)
    exact Finset.card_pos.mp (by rw [← monomialDeg_def]; omega)
  refine ⟨fun α ↦ if h : f α ≠ 0 then (hne_supp α h).choose else Classical.arbitrary ι,
    fun α hfα ↦ ?_⟩
  dsimp only
  split_ifs
  exact (hne_supp α hfα).choose_spec

/-- The homogeneous linear overestimating polynomial $M_\tau f$ associated to a coefficient vector
$f$ and variable selector $\tau$, routing each nonzero coefficient $f_\alpha$ to `unitExp (τ α)`. -/
@[expose] noncomputable def selectorLinearPoly {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid R] (f : (ι → Bool) → R) (τ : (ι → Bool) → ι) : (ι → Bool) → R :=
  let _ := Classical.decPred fun α : ι → Bool ↦ f α ≠ 0
  ∑ α ∈ Finset.univ.filter (fun α ↦ f α ≠ 0), fun β ↦ if β = unitExp (τ α) then f α else 0

lemma selectorLinearPoly_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid R]
    (f : (ι → Bool) → R) (τ : (ι → Bool) → ι) :
    selectorLinearPoly f τ =
      let _ := Classical.decPred fun α : ι → Bool ↦ f α ≠ 0
      ∑ α ∈ Finset.univ.filter (fun α ↦ f α ≠ 0),
        fun β ↦ if β = unitExp (τ α) then f α else 0 := rfl

private lemma selectorLinearPoly_eq_univ_sum {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid R] (f : (ι → Bool) → R) (τ : (ι → Bool) → ι) :
    selectorLinearPoly f τ =
      ∑ α : ι → Bool, fun β ↦ if β = unitExp (τ α) then f α else 0 := by
  rw [selectorLinearPoly_def]
  ext β; simp only [Finset.sum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun α _ ↦ by by_cases hfα : f α = 0 <;> simp [hfα]

/-- Every `selectorLinearPoly f τ` is a homogeneous linear pseudo-Boolean polynomial. -/
lemma isHomogLinearPoly_selectorLinearPoly {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid R] (f : (ι → Bool) → R) (τ : (ι → Bool) → ι) :
    IsHomogLinearPoly (selectorLinearPoly f τ) := by
  intro β hdeg
  rw [selectorLinearPoly_eq_univ_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hne : β ≠ unitExp (τ α) := fun h ↦ by rw [h, monomialDeg_unitExp] at hdeg; exact hdeg rfl
  simp [hne]

/-- Continuous evaluation formula $(M_\tau f)(x) = \sum_{\alpha \in \{0,1\}^\iota}
f_\alpha x_{\tau(\alpha)}$ for `selectorLinearPoly`. -/
lemma evalReal_selectorLinearPoly {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (f : (ι → Bool) → R) (τ : (ι → Bool) → ι) (x : ι → R) :
    evalReal (selectorLinearPoly f τ) x = ∑ α : ι → Bool, f α * x (τ α) := by
  rw [selectorLinearPoly_eq_univ_sum]
  change evalRealLinearMap x (∑ α : ι → Bool, fun β ↦ if β = unitExp (τ α) then f α else 0) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [evalRealLinearMap_apply, evalReal_eq_sum, Finset.sum_eq_single (unitExp (τ α))]
  · simp [boolSupport_unitExp]
  · intro β _ hne; simp [hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma finset_prod_Icc_zero_one {α : Type*} (s : Finset α) (y : α → ℝ)
    (hy : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ ∏ i ∈ s, y i ∧ ∏ i ∈ s, y i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨h0, h1⟩ := ih fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
    rcases hy a (Finset.mem_insert_self a s) with ⟨hya0, hya1⟩
    exact ⟨mul_nonneg hya0 h0, by nlinarith⟩

/-- **Variable-Selector Overestimation**: for every $f \in \mathsf{PS}_\iota(\mathbb{R})$ and every
variable selector $\tau$ of $f$, $M_\tau f - f \in \mathsf{BN}_\iota$. -/
theorem selectorLinearPoly_sub_mem_binaryNonnegCone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {τ : (ι → Bool) → ι} (hf : IsPS f) (hτ : IsPolyVarSelector f τ) :
    selectorLinearPoly f τ - f ∈ binaryNonnegCone ι := by
  rw [mem_binaryNonnegCone_iff, isBinaryNonneg_iff_forall_mem_Icc]
  intro y hy
  rw [evalReal_sub, sub_nonneg, evalReal_selectorLinearPoly, evalReal_eq_sum]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  by_cases hf0 : f α = 0
  · simp [hf0]
  · have h2 : 2 ≤ monomialDeg α := by by_contra hlt; exact hf0 (hf.1 α (by omega))
    have hf_nonneg : 0 ≤ f α := hf.2 α h2
    have hmem : τ α ∈ BooleanFunction.boolSupport α := hτ α hf0
    rw [← Finset.mul_prod_erase (BooleanFunction.boolSupport α) y hmem]
    have hprod_le : ∏ i ∈ (BooleanFunction.boolSupport α).erase (τ α), y i ≤ 1 :=
      (finset_prod_Icc_zero_one _ y fun i _ ↦ hy i).2
    have hy_le : y (τ α) * ∏ i ∈ (BooleanFunction.boolSupport α).erase (τ α), y i ≤ y (τ α) := by
      nlinarith [(hy (τ α)).1]
    exact mul_le_mul_of_nonneg_left hy_le hf_nonneg

/-- **Pointwise Exactness of Variable-Selector Overestimators**: for a nonempty finite index set
$\iota$, every $f \in \mathsf{PS}_\iota(\mathbb{R})$, and every $x \in \{0, 1\}^\iota$, some
variable selector $\tau$ of $f$ satisfies $(M_\tau f)(x) = f(x)$. -/
theorem exists_isPolyVarSelector_evalCube_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {f : (ι → Bool) → ℝ} (hf : IsPS f) (x : ι → Bool) :
    ∃ τ : (ι → Bool) → ι,
      IsPolyVarSelector f τ ∧ evalCube (selectorLinearPoly f τ) x = evalCube f x := by
  classical
  have hne_supp : ∀ α : ι → Bool, f α ≠ 0 → (BooleanFunction.boolSupport α).Nonempty := by
    intro α hfα
    have hnot1 : ¬ monomialDeg α ≤ 1 := fun h1 ↦ hfα (hf.1 α h1)
    exact Finset.card_pos.mp (by rw [← monomialDeg_def]; omega)
  have hex_false : ∀ α : ι → Bool, ¬ α ≤ x →
      ∃ i ∈ BooleanFunction.boolSupport α, x i = false := by
    intro α hnot
    by_contra! hall; apply hnot; intro i
    cases hαi : α i
    · exact Bool.false_le _
    · rw [Bool.eq_true_of_not_eq_false (hall i (BooleanFunction.mem_boolSupport_iff.mpr hαi))]
  let τ : (ι → Bool) → ι := fun α ↦
    if hfα : f α ≠ 0 then
      if hle : α ≤ x then (hne_supp α hfα).choose else (hex_false α hle).choose
    else Classical.arbitrary ι
  have hτ : IsPolyVarSelector f τ := by
    intro α hfα; dsimp only [τ]
    split_ifs with hle
    · exact (hne_supp α hfα).choose_spec
    · exact (hex_false α hle).choose_spec.1
  refine ⟨τ, hτ, ?_⟩
  rw [← evalReal_toReal, evalReal_selectorLinearPoly, evalCube_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hf0 : f α = 0
  · simp [hf0]
  · by_cases hle : α ≤ x
    · have hα_true : α (τ α) = true := BooleanFunction.mem_boolSupport_iff.mp (hτ α hf0)
      have hx_true : x (τ α) = true := Bool.eq_true_of_true_le (hα_true ▸ hle (τ α))
      simp [hle, hx_true]
    · have hx_false : x (τ α) = false := by
        dsimp only [τ]
        split_ifs with h₁
        · exact (hex_false α hle).choose_spec.2
        · exact absurd hf0 h₁
      simp [hle, hx_false]

/-- On a nonempty finite index set $\iota$, `evalCube f x` is the minimum of
`evalCube (selectorLinearPoly f τ) x` over all variable selectors $\tau$ of $f \in
\mathsf{PS}_\iota(\mathbb{R})$. -/
theorem isLeast_evalCube_selectorLinearPoly {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {f : (ι → Bool) → ℝ} (hf : IsPS f) (x : ι → Bool) :
    IsLeast
      ((fun τ ↦ evalCube (selectorLinearPoly f τ) x) '' {τ | IsPolyVarSelector f τ})
      (evalCube f x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨τ, hτ, heq⟩ := exists_isPolyVarSelector_evalCube_eq hf x
    exact ⟨τ, hτ, heq⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    have hbn := selectorLinearPoly_sub_mem_binaryNonnegCone hf hτ x
    rw [evalCube_sub, sub_nonneg] at hbn; exact hbn

end PaperLib.Optimization.PseudoBoolean
