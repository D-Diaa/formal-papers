module

public import PaperLib.NumberTheory.GaloisRepresentations.MoretBailly.GaloisDisjointness
public import PaperLib.NumberTheory.GaloisRepresentations.MoretBailly.KrasnerPolynomial
public import PaperLib.NumberTheory.GaloisRepresentations.MoretBailly.LocalSplitting
public import PaperLib.NumberTheory.GaloisRepresentations.MoretBailly.PotentialAutomorphy
public import PaperLib.NumberTheory.GaloisRepresentations.MoretBailly.SkolemSplitField
public import PaperLib.NumberTheory.GaloisRepresentations.MoretBailly.WeakApproximation

/-!
# Moret-Bailly Local-Global Split Extensions and Potential Automorphy

This headline synthesis module unites the six Moret-Bailly foundational pillars into the global
local-global polynomial splitting, Hensel smooth-hypersurface lifting, and multi-prime potential
automorphy bridge of L. Moret-Bailly (*Groupes de Picard et problèmes de Skolem I–II*, Ann. Sci.
École Norm. Sup. **22**, 1989, 161–195) and M. Harris, N. Shepherd-Barron, and R. Taylor
(*A family of Calabi-Yau varieties and potential automorphy*, Ann. of Math. **171**, 2010,
779–813).

## Main Results

1. **Global Irreducible Krasner–Artin–Whaples Splitting Theorem**:
   - `primePlaceFamily`: canonical `PlaceFamily ℚ ι` attached to any injective family of primes
     `p : ι → ℕ`.
   - `padicPolynomialMap` and `maxCoeffDist_padicPolynomialMap_le`: exact ultrametric bridge from
     `Rat.AbsoluteValue.padic p` on `ℚ[X]` to `KrasnerPolynomial.maxCoeffDist` on `ℚ_[p][X]`.
   - `exists_irreducible_monic_rat_krasner_totallySplit_at_primes`: for any finite family of
     distinct primes `p i`, degree `d ≥ 1`, injective rational root targets `a i : Fin d → ℚ`, and
     radii `ε i > 0`, constructs a single global monic irreducible separable polynomial
     `P ∈ ℚ[X]` of degree `d` that is `IsLocallyTotallySplitIn` the union of closed balls
     `⋃ j, closedBall (a i j) (ε i) ⊆ ℚ_[p i]` at every `i`, factoring every `L / ℚ_[p i]`
     splitting-field embedding through `ℚ_[p i]`.
2. **Disjoint Skolem–Moret-Bailly Extensions & Smooth `p`-adic Hypersurface Lifting**:
   - `skolemQuadPoly` and `isLocallyTotallySplitIn_skolemQuadPoly_of_padicQuadSplits`: links CRT
     Skolem discriminants `D ≡ a_p^2` to `LocalSplitting.IsLocallyTotallySplitIn` in the unit
     sphere `{z ∈ ℚ_[p] | ‖z‖ = 1}`.
   - `exists_disjoint_skolem_quad_and_smooth_hypersurface_lifts`: produces a degree-`2` Galois
     extension `E = ℚ(√D)` linearly disjoint from any prescribed finite Galois extension `K / ℚ`
     (with `Gal(E ⊔ K / E) ≃* Gal(K / ℚ)` and `Gal(E ⊔ K / ℚ) ≃* Gal(E / ℚ) × Gal(K / ℚ)`),
     locally totally split in the `p`-adic unit sphere at every `p ∈ S`, and lifting arbitrary
     `p^(-r)`-approximate `E`-points on smooth `ℤ_[p]`-hypersurfaces to exact smooth points.
   - `exists_real_multiquad_tower_disjoint_and_rep_preservation`: constructs a degree-`2^m`
     totally real abelian Galois multiquadratic extension `M / ℚ` linearly disjoint from `K`,
     locally totally split at all `p ∈ S` to precision `p^(k p + 1)`, and preserving both the
     monoid-homomorphism image and `Representation.IsIrreducible` of any `Gal(K/ℚ)`-representation.
3. **Unified Moret-Bailly Two-Prime Potential Automorphy Synthesis**:
   - `moretBailly_solvable_two_prime_potential_automorphy`: combines avoidance of a Galois
     extension `L` containing `residualAvoidanceField ρ₁ ρ₂ χ`, simultaneous matrix/determinant/
     irreducibility preservation, and the Taylor–HSBT family-fiber two-prime congruence bridge.
   - `exists_real_skolem_disjoint_two_prime_matrix_preservation`: unconditional totally real
     Skolem realization over `ℚ` simultaneously splitting at `S` and preserving two residual
     matrix representations `(ρ₁, ρ₂)` and auxiliary character `χ`.
4. **Concrete Arithmetic Witnesses & Five-Regime Sharpness Obstructions**:
   - `exists_irreducible_quadratic_totallySplit_padic3_padic5`,
     `concrete_skolem_fifteen_disjoint_and_padic5_weierstrass_lift`,
     `moretBailly_normality_and_separability_sharpness`,
     `moretBailly_place_inequivalence_sharpness`, and
     `moretBailly_geometric_rep_sharpness_obstructions`.
-/

@[expose] public section

open IntermediateField Polynomial
open NumberTheory.GaloisRepresentations.GaloisDisjointness
open NumberTheory.GaloisRepresentations.KrasnerPolynomial
open NumberTheory.GaloisRepresentations.LocalSplitting
open NumberTheory.GaloisRepresentations.PotentialAutomorphy
open NumberTheory.GaloisRepresentations.SkolemSplitField
open NumberTheory.GaloisRepresentations.WeakApproximation

namespace NumberTheory.GaloisRepresentations.MoretBaillyExtension

/-! ### 1. Prime Place Families and Global Krasner–Artin–Whaples Polynomial Splitting -/

section GlobalKrasnerWeakApproximation

/-- The `p`-adic specialization `P.map (algebraMap ℚ ℚ_[p])` of a rational polynomial `P ∈ ℚ[X]`. -/
noncomputable def padicPolynomialMap (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) :
    Polynomial ℚ_[p] :=
  P.map (algebraMap ℚ ℚ_[p])

/-- Unfolding identity for `padicPolynomialMap`. -/
theorem padicPolynomialMap_def (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) :
    padicPolynomialMap p P = P.map (algebraMap ℚ ℚ_[p]) :=
  rfl

@[simp]
theorem padicPolynomialMap_zero (p : ℕ) [Fact p.Prime] :
    padicPolynomialMap p 0 = 0 := by
  simp [padicPolynomialMap]

@[simp]
theorem padicPolynomialMap_one (p : ℕ) [Fact p.Prime] :
    padicPolynomialMap p 1 = 1 := by
  simp [padicPolynomialMap]

@[simp]
theorem padicPolynomialMap_X (p : ℕ) [Fact p.Prime] :
    padicPolynomialMap p Polynomial.X = Polynomial.X := by
  simp [padicPolynomialMap]

@[simp]
theorem padicPolynomialMap_C (p : ℕ) [Fact p.Prime] (c : ℚ) :
    padicPolynomialMap p (Polynomial.C c) = Polynomial.C (c : ℚ_[p]) := by
  simp [padicPolynomialMap]

/-- `padicPolynomialMap` preserves monicity. -/
theorem monic_padicPolynomialMap (p : ℕ) [Fact p.Prime] {P : Polynomial ℚ} (hP : P.Monic) :
    (padicPolynomialMap p P).Monic :=
  hP.map (algebraMap ℚ ℚ_[p])

/-- `padicPolynomialMap` preserves `natDegree` because `ℚ →+* ℚ_[p]` is injective. -/
theorem natDegree_padicPolynomialMap (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) :
    (padicPolynomialMap p P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℚ_[p])) P

/-- Mapping `monicSplitProd a` from `ℚ[X]` to `ℚ_[p][X]` yields `monicSplitProd` of the cast
root tuple `j ↦ (a j : ℚ_[p])`. -/
theorem padicPolynomialMap_monicSplitProd (p : ℕ) [Fact p.Prime] {d : ℕ} (a : Fin d → ℚ) :
    padicPolynomialMap p (monicSplitProd a) = monicSplitProd (fun j : Fin d => (a j : ℚ_[p])) := by
  rw [padicPolynomialMap_def, monicSplitProd_def, monicSplitProd_def, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

/-- The `p`-adic norm of a rational number cast into `ℚ_[p]` agrees with
`Rat.AbsoluteValue.padic p`. -/
theorem norm_ratCast_padic_eq (p : ℕ) [Fact p.Prime] (q : ℚ) :
    ‖(q : ℚ_[p])‖ = Rat.AbsoluteValue.padic p q := by
  rw [Rat.AbsoluteValue.padic_eq_padicNorm, Padic.eq_padicNorm]

/-- Coefficient-wise `p`-adic proximity on `ℚ[X]` bounds `maxCoeffDist` after mapping to
`ℚ_[p][X]`. -/
theorem maxCoeffDist_padicPolynomialMap_le (p : ℕ) [Fact p.Prime] {P Q : Polynomial ℚ}
    {B : ℝ} (hB : 0 ≤ B)
    (hcoeff : ∀ k : ℕ, Rat.AbsoluteValue.padic p (P.coeff k - Q.coeff k) ≤ B) :
    maxCoeffDist (padicPolynomialMap p P) (padicPolynomialMap p Q) ≤ B := by
  refine (maxCoeffDist_le_iff hB).mpr fun k => ?_
  rw [padicPolynomialMap_def, padicPolynomialMap_def, Polynomial.coeff_map, Polynomial.coeff_map]
  have hsub :
      (algebraMap ℚ ℚ_[p] (P.coeff k) - algebraMap ℚ ℚ_[p] (Q.coeff k)) =
        ((P.coeff k - Q.coeff k : ℚ) : ℚ_[p]) := by
    simp
  rw [hsub, norm_ratCast_padic_eq]
  exact hcoeff k

/-- Strict coefficient-wise `p`-adic proximity for monic degree-`d` polynomials strictly bounds
`maxCoeffDist` on `ℚ_[p][X]`. -/
theorem maxCoeffDist_padicPolynomialMap_lt_of_monic_eq_natDegree (p : ℕ) [Fact p.Prime]
    {P Q : Polynomial ℚ} {d : ℕ} (hPm : P.Monic) (hQm : Q.Monic)
    (hPd : P.natDegree = d) (hQd : Q.natDegree = d) {η : ℝ} (hη : 0 < η)
    (hcoeff : ∀ k < d, Rat.AbsoluteValue.padic p (P.coeff k - Q.coeff k) < η) :
    maxCoeffDist (padicPolynomialMap p P) (padicPolynomialMap p Q) < η := by
  classical
  by_cases hd0 : d = 0
  · have hPQ : P = Q := by
      ext k
      rcases eq_or_ne k 0 with rfl | hk0
      · have hcP : P.coeff 0 = 1 := by
          rw [← hd0, ← hPd, P.coeff_natDegree, hPm.leadingCoeff]
        have hcQ : Q.coeff 0 = 1 := by
          rw [← hd0, ← hQd, Q.coeff_natDegree, hQm.leadingCoeff]
        rw [hcP, hcQ]
      · have hkP : P.natDegree < k := by omega
        have hkQ : Q.natDegree < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hkP,
          Polynomial.coeff_eq_zero_of_natDegree_lt hkQ]
    subst hPQ
    simpa using hη
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    let S_idx : Finset ℕ := Finset.range d
    have hS_ne : S_idx.Nonempty := ⟨0, Finset.mem_range.mpr hd_pos⟩
    let B : ℝ := S_idx.sup' hS_ne fun k => Rat.AbsoluteValue.padic p (P.coeff k - Q.coeff k)
    have hB_lt : B < η :=
      (Finset.sup'_lt_iff hS_ne).mpr fun k hk => hcoeff k (Finset.mem_range.mp hk)
    have hB_nonneg : 0 ≤ B :=
      le_trans (AbsoluteValue.nonneg _ _)
        (Finset.le_sup' (f := fun k => Rat.AbsoluteValue.padic p (P.coeff k - Q.coeff k))
          (Finset.mem_range.mpr hd_pos))
    refine lt_of_le_of_lt (maxCoeffDist_padicPolynomialMap_le p hB_nonneg fun k => ?_) hB_lt
    rcases lt_trichotomy k d with hlt | rfl | hgt
    · exact Finset.le_sup' (f := fun j => Rat.AbsoluteValue.padic p (P.coeff j - Q.coeff j))
        (Finset.mem_range.mpr hlt)
    · have hcP : P.coeff k = 1 := by
        rw [← hPd, P.coeff_natDegree, hPm.leadingCoeff]
      have hcQ : Q.coeff k = 1 := by
        rw [← hQd, Q.coeff_natDegree, hQm.leadingCoeff]
      have hlead : P.coeff k - Q.coeff k = 0 := by rw [hcP, hcQ, sub_self]
      simpa [hlead] using hB_nonneg
    · have hkP : P.natDegree < k := hPd ▸ hgt
      have hkQ : Q.natDegree < k := hQd ▸ hgt
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hkP,
        Polynomial.coeff_eq_zero_of_natDegree_lt hkQ, sub_self, map_zero]
      exact hB_nonneg

/-- Canonical `PlaceFamily ℚ ι` attached to any injective family of primes `p : ι → ℕ`. -/
noncomputable def primePlaceFamily {ι : Type*} (p : ι → ℕ) [hp : ∀ i : ι, Fact (p i).Prime]
    (hinj : Function.Injective p) : PlaceFamily ℚ ι :=
  PlaceFamily.ofStandardRat (fun i => @Rat.AbsoluteValue.padic (p i) (hp i))
    (fun i => .padic (p i))
    (fun i j hij => by
      by_contra hne
      exact padic_ne_padic (hp := hp i) (hq := hp j) (fun hp_eq => hne (hinj hp_eq)) hij)

@[simp]
theorem primePlaceFamily_v {ι : Type*} (p : ι → ℕ) [hp : ∀ i : ι, Fact (p i).Prime]
    (hinj : Function.Injective p) (i : ι) :
    (primePlaceFamily p hinj).v i = @Rat.AbsoluteValue.padic (p i) (hp i) :=
  rfl

/-- Union of closed `p`-adic balls `⋃ j : Fin d, closedBall (a j) ε` in `ℚ_[p]` around rational
target centers `a : Fin d → ℚ`. -/
noncomputable def padicTargetBallUnion (p : ℕ) [Fact p.Prime] {d : ℕ} (a : Fin d → ℚ) (ε : ℝ) :
    Set ℚ_[p] :=
  ⋃ j : Fin d, Metric.closedBall (a j : ℚ_[p]) ε

@[scoped simp]
theorem mem_padicTargetBallUnion_iff (p : ℕ) [Fact p.Prime] {d : ℕ} (a : Fin d → ℚ) (ε : ℝ)
    (z : ℚ_[p]) :
    z ∈ padicTargetBallUnion p a ε ↔ ∃ j : Fin d, ‖z - (a j : ℚ_[p])‖ ≤ ε := by
  simp [padicTargetBallUnion, Metric.mem_closedBall, dist_eq_norm]

/-- **Global Irreducible Krasner–Artin–Whaples Local Total-Splitting Theorem (Moret-Bailly §1).**
For any finite family of pairwise distinct primes `p : ι → ℕ`, degree `d ≥ 1`, injective rational
root configurations `a : ι → Fin d → ℚ`, and radii `ε : ι → ℝ` with `0 < ε i`, there exists a
single global monic irreducible separable polynomial `P ∈ ℚ[X]` of degree `d` such that for every
`i : ι`:
1. `P` splits completely in `ℚ_[p i]` as `padicPolynomialMap (p i) P = monicSplitProd b` with `d`
   distinct roots `b j` satisfying `‖b j - a i j‖ ≤ ε i`;
2. `IsLocallyTotallySplitIn P ℚ_[p i] (padicTargetBallUnion (p i) (a i) (ε i))` holds;
3. Every splitting-field embedding `ι_L : E →ₐ[ℚ] L` into an extension `L / ℚ_[p i]` factors
   through `ℚ_[p i]` and maps all roots of `P` into the prescribed union of `ε i`-balls. -/
theorem exists_irreducible_monic_rat_krasner_totallySplit_at_primes
    {ι : Type*} [Finite ι] (p : ι → ℕ) [hp : ∀ i : ι, Fact (p i).Prime]
    (hp_inj : Function.Injective p) {d : ℕ} (hd : 0 < d)
    (a : ι → Fin d → ℚ) (ha_inj : ∀ i : ι, Function.Injective (a i))
    (ε : ι → ℝ) (hε : ∀ i : ι, 0 < ε i) :
    ∃ P : Polynomial ℚ,
      P.Monic ∧ P.natDegree = d ∧ Irreducible P ∧ P.Separable ∧
      (∀ i : ι, ∃ b : Fin d → ℚ_[p i],
        (∀ j : Fin d, ‖b j - (a i j : ℚ_[p i])‖ ≤ ε i) ∧
        Function.Injective b ∧
        padicPolynomialMap (p i) P = monicSplitProd b) ∧
      (∀ i : ι, IsLocallyTotallySplitIn P ℚ_[p i]
        (padicTargetBallUnion (p i) (a i) (ε i))) ∧
      (∀ (i : ι) (E : Type*) [Field E] [Algebra ℚ E] [Polynomial.IsSplittingField ℚ E P]
        (L : Type*) [Field L] [Algebra ℚ L] [Algebra ℚ_[p i] L] [IsScalarTower ℚ ℚ_[p i] L]
        (ι_L : E →ₐ[ℚ] L),
        ∃ ι₀ : E →ₐ[ℚ] ℚ_[p i],
          (IsScalarTower.toAlgHom ℚ ℚ_[p i] L).comp ι₀ = ι_L ∧
          ∀ θ ∈ P.rootSet E, ι₀ θ ∈ padicTargetBallUnion (p i) (a i) (ε i)) := by
  have ha_cast_inj : ∀ i : ι, Function.Injective (fun j : Fin d => (a i j : ℚ_[p i])) :=
    fun i j₁ j₂ h => ha_inj i (RingHom.injective (algebraMap ℚ ℚ_[p i]) h)
  have hex_η : ∀ i : ι, ∃ η > 0, ∀ g : Polynomial ℚ_[p i], g.Monic → g.natDegree = d →
      maxCoeffDist (monicSplitProd (fun j : Fin d => (a i j : ℚ_[p i]))) g < η →
      ∃ b : Fin d → ℚ_[p i],
        (∀ j : Fin d, ‖b j - (a i j : ℚ_[p i])‖ ≤ ε i) ∧
        Function.Injective b ∧ g = monicSplitProd b ∧ g.Splits :=
    fun i => exists_pos_radius_totallySplit (ha_cast_inj i) (hε i)
  choose η hη_pos hη_split using hex_η
  let P_loc : ι → Polynomial ℚ := fun i => monicSplitProd (a i)
  have hP_loc_monic : ∀ i : ι, (P_loc i).Monic := fun i => monic_monicSplitProd (a i)
  have hP_loc_deg : ∀ i : ι, (P_loc i).natDegree = d := fun i => natDegree_monicSplitProd (a i)
  obtain ⟨P, hPm, hPd, hPi, hPa⟩ :=
    (primePlaceFamily p hp_inj).exists_irreducible_monic_natDegree_coeff_sub_lt
      hd P_loc hP_loc_monic hP_loc_deg η hη_pos
  have hPsep : P.Separable := hPi.separable
  have hlocal_balls : ∀ i : ι, ∃ b : Fin d → ℚ_[p i],
      (∀ j : Fin d, ‖b j - (a i j : ℚ_[p i])‖ ≤ ε i) ∧
      Function.Injective b ∧ padicPolynomialMap (p i) P = monicSplitProd b := by
    intro i
    have hdist_lt :
        maxCoeffDist (monicSplitProd (fun j : Fin d => (a i j : ℚ_[p i])))
          (padicPolynomialMap (p i) P) < η i := by
      rw [← padicPolynomialMap_monicSplitProd (p i) (a i), maxCoeffDist_comm]
      refine maxCoeffDist_padicPolynomialMap_lt_of_monic_eq_natDegree (p i) hPm
        (hP_loc_monic i) hPd (hP_loc_deg i) (hη_pos i) fun k hk => ?_
      simpa [primePlaceFamily_v] using hPa i k hk
    obtain ⟨b, hb_ball, hb_inj, hb_eq, _⟩ :=
      hη_split i (padicPolynomialMap (p i) P) (monic_padicPolynomialMap (p i) hPm)
        ((natDegree_padicPolynomialMap (p i) P).trans hPd) hdist_lt
    exact ⟨b, hb_ball, hb_inj, hb_eq⟩
  have htot_split : ∀ i : ι,
      IsLocallyTotallySplitIn P ℚ_[p i] (padicTargetBallUnion (p i) (a i) (ε i)) := by
    intro i
    obtain ⟨b, hb_ball, _, hb_eq⟩ := hlocal_balls i
    rw [isLocallyTotallySplitIn_def]
    refine ⟨hPm, hPsep, ?_, ?_⟩
    · change (padicPolynomialMap (p i) P).Splits
      rw [hb_eq]
      exact splits_monicSplitProd b
    · intro x hx
      change (padicPolynomialMap (p i) P).IsRoot x at hx
      rw [hb_eq, Polynomial.IsRoot.def, eval_monicSplitProd, Finset.prod_eq_zero_iff] at hx
      obtain ⟨j, _, hj0⟩ := hx
      rw [mem_padicTargetBallUnion_iff]
      exact ⟨j, by simpa [sub_eq_zero.mp hj0] using hb_ball j⟩
  refine ⟨P, hPm, hPd, hPi, hPsep, hlocal_balls, htot_split, ?_⟩
  intro i E _ _ _ L _ _ _ _ ι_L
  have hf_emb := (htot_split i).isSplittingField_embedding_subset ι_L
  obtain ⟨ι₀, hcomp, _⟩ := hf_emb.2.2
  refine ⟨ι₀, hcomp, fun θ hθ => ?_⟩
  obtain ⟨w, hw_mem, hw_eq⟩ := hf_emb.1 θ hθ
  have hθ_eq : ι₀ θ = w :=
    RingHom.injective (algebraMap ℚ_[p i] L) ((DFunLike.congr_fun hcomp θ).trans hw_eq.symm)
  rwa [hθ_eq]

end GlobalKrasnerWeakApproximation

/-! ### 2. Disjoint Skolem Extensions and Smooth `p`-adic Hypersurface Lifting -/

section DisjointSkolemAndSmoothLifting

/-- The monic quadratic Skolem polynomial `X ^ 2 - C (D : ℚ) ∈ ℚ[X]`. -/
noncomputable def skolemQuadPoly (D : ℕ) : Polynomial ℚ :=
  Polynomial.X ^ 2 - Polynomial.C (D : ℚ)

/-- Unfolding identity for `skolemQuadPoly`. -/
theorem skolemQuadPoly_def (D : ℕ) :
    skolemQuadPoly D = Polynomial.X ^ 2 - Polynomial.C (D : ℚ) :=
  rfl

@[simp]
theorem skolemQuadPoly_zero :
    skolemQuadPoly 0 = Polynomial.X ^ 2 := by
  simp [skolemQuadPoly]

/-- `skolemQuadPoly D` is always monic. -/
theorem monic_skolemQuadPoly (D : ℕ) : (skolemQuadPoly D).Monic :=
  Polynomial.monic_X_pow_sub_C (D : ℚ) two_ne_zero

/-- `skolemQuadPoly D` has degree `2`. -/
theorem natDegree_skolemQuadPoly (D : ℕ) : (skolemQuadPoly D).natDegree = 2 := by
  rw [skolemQuadPoly_def]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]

/-- For `D > 0`, `skolemQuadPoly D` is separable over `ℚ`. -/
theorem separable_skolemQuadPoly_of_pos {D : ℕ} (hD : 0 < D) :
    (skolemQuadPoly D).Separable := by
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [skolemQuadPoly_def]
  refine (Polynomial.isCoprime_iff_aeval_ne_zero _ _).mpr fun {A} _ _ _ x => ?_
  by_cases hx0 : x = 0
  · left
    subst hx0
    have hmap_ne : algebraMap ℚ A (D : ℚ) ≠ 0 :=
      ((IsUnit.mk0 (D : ℚ) hD_ne).map (algebraMap ℚ A)).ne_zero
    simpa using hmap_ne
  · right
    have hder : Polynomial.aeval x
        (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C (D : ℚ))) =
          algebraMap ℚ A 2 * x := by
      rw [sq, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
        Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, one_mul, map_add,
        Polynomial.aeval_X, map_ofNat]
      ring
    rw [hder]
    exact mul_ne_zero (((IsUnit.mk0 (2 : ℚ) (by norm_num)).map (algebraMap ℚ A)).ne_zero) hx0

/-- Whenever `D > 0` satisfies `PadicQuadSplits p D a k` with `¬ (p : ℤ) ∣ a`, `skolemQuadPoly D`
is locally totally split inside the `p`-adic unit sphere `{z ∈ ℚ_[p] | ‖z‖ = 1}`. -/
theorem isLocallyTotallySplitIn_skolemQuadPoly_of_padicQuadSplits (p : ℕ) [hp : Fact p.Prime]
    {D : ℕ} (hD : 0 < D) {a : ℤ} {k : ℕ} (ha : ¬ (p : ℤ) ∣ a)
    (hsplit : PadicQuadSplits p D a k) :
    IsLocallyTotallySplitIn (skolemQuadPoly D) ℚ_[p] {z : ℚ_[p] | ‖z‖ = 1} := by
  obtain ⟨y, hy_sq, hy_mod⟩ := hsplit.exists_toZModPow_eq
  have hy_norm : ‖(y : ℚ_[p])‖ = 1 := by
    rw [PadicInt.norm_coe]
    by_contra hne1
    have hlt1 : ‖y‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one y) hne1
    have hdvd_y : (p : ℤ_[p]) ∣ y := (PadicInt.norm_lt_one_iff_dvd y).mp hlt1
    obtain ⟨u, rfl⟩ := hdvd_y
    have hp_zmod : PadicInt.toZModPow 1 (p : ℤ_[p]) = 0 := by
      rw [map_natCast]
      exact (ZMod.natCast_eq_zero_iff p (p ^ 1)).mpr (by simp)
    have hzero_zmod : PadicInt.toZModPow 1 ((p : ℤ_[p]) * u) = 0 := by
      rw [map_mul, hp_zmod, zero_mul]
    have hk_hom : ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ (Nat.zero_le k))) (ZMod (p ^ 1))
        (PadicInt.toZModPow (k + 1) ((p : ℤ_[p]) * u)) =
        PadicInt.toZModPow 1 ((p : ℤ_[p]) * u) :=
      PadicInt.cast_toZModPow 1 (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) _
    rw [hy_mod, map_intCast] at hk_hom
    rw [hzero_zmod, pow_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at hk_hom
    exact ha hk_hom
  rw [isLocallyTotallySplitIn_def]
  refine ⟨monic_skolemQuadPoly D, separable_skolemQuadPoly_of_pos hD, ?_, ?_⟩
  · simpa [skolemQuadPoly_def] using hsplit.splits_padic
  · intro z hz
    have hz_sq : z ^ 2 = (D : ℚ_[p]) := by
      have hev : z ^ 2 - (D : ℚ_[p]) = 0 := by simpa [skolemQuadPoly_def] using hz
      exact sub_eq_zero.mp hev
    have hy_cast_sq : (y : ℚ_[p]) ^ 2 = (D : ℚ_[p]) := by
      simpa using congrArg (algebraMap ℤ_[p] ℚ_[p]) hy_sq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hz_sq.trans hy_cast_sq.symm) with rfl | rfl
    · exact hy_norm
    · simpa using hy_norm

/-- Every quadratic extension `ℚ⟮β⟯` generated by `β ^ 2 = D` is a splitting field of
`skolemQuadPoly D` over `ℚ`. -/
theorem isSplittingField_adjoin_sq_skolemQuadPoly {Ω : Type*} [Field Ω] [CharZero Ω]
    {D : ℕ} {β : Ω} (hβ : β ^ 2 = (D : Ω)) :
    Polynomial.IsSplittingField ℚ (ℚ⟮β⟯ : IntermediateField ℚ Ω) (skolemQuadPoly D) := by
  let E : IntermediateField ℚ Ω := ℚ⟮β⟯
  let bE : E := ⟨β, IntermediateField.mem_adjoin_simple_self ℚ β⟩
  have hbE_sq : bE ^ 2 = (D : E) := by
    ext
    simpa [bE] using hβ
  have hfac :
      (skolemQuadPoly D).map (algebraMap ℚ E) =
        (Polynomial.X - Polynomial.C bE) * (Polynomial.X + Polynomial.C bE) := by
    have hmap : (skolemQuadPoly D).map (algebraMap ℚ E) =
        Polynomial.X ^ 2 - Polynomial.C (D : E) := by
      simp [skolemQuadPoly_def]
    rw [hmap, ← hbE_sq, Polynomial.C_pow]
    ring
  refine ⟨?_, ?_⟩
  · rw [hfac]
    exact Polynomial.Splits.mul (Polynomial.Splits.X_sub_C bE) (Polynomial.Splits.X_add_C bE)
  · rw [eq_top_iff]
    have hbE_root : bE ∈ (skolemQuadPoly D).rootSet E := by
      rw [Polynomial.mem_rootSet_of_ne (fun h0 => by
        have hd := congrArg Polynomial.natDegree h0
        simp [natDegree_skolemQuadPoly] at hd)]
      simp [skolemQuadPoly_def, hbE_sq]
    let S_alg : Subalgebra ℚ E := Algebra.adjoin ℚ ((skolemQuadPoly D).rootSet E)
    have hbE_mem : bE ∈ S_alg := Algebra.subset_adjoin hbE_root
    have _ : FiniteDimensional ℚ E :=
      (finrank_adjoin_sq_le_two (d := (D : ℚ)) (by simpa using hβ)).1
    let liftF : IntermediateField ℚ Ω :=
      { S_alg.map E.val with
        inv_mem' := by
          rintro _ ⟨z, hz, rfl⟩
          by_cases hz0 : z = 0
          · subst hz0
            simp
          · let zS : S_alg := ⟨z, hz⟩
            have hzS_ne : zS ≠ 0 := fun h0 => hz0 (congrArg Subtype.val h0)
            let mulL : S_alg →ₗ[ℚ] S_alg := LinearMap.mulLeft ℚ zS
            have hinj : Function.Injective mulL := fun w₁ w₂ hw =>
              mul_left_cancel₀ hzS_ne hw
            obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hinj 1
            have hzw : z * w.1 = 1 := congrArg Subtype.val hw
            have hw_eq : w.1 = z⁻¹ := eq_inv_of_mul_eq_one_right hzw
            exact ⟨z⁻¹, hw_eq ▸ w.2, rfl⟩ }
    have hE_le : E ≤ liftF :=
      IntermediateField.adjoin_simple_le_iff.mpr ⟨bE, hbE_mem, rfl⟩
    intro x _
    obtain ⟨z, hz_mem, hz_eq⟩ := hE_le x.2
    have hzx : z = x := Subtype.ext hz_eq
    rwa [← hzx]

/-- **Unconditional Disjoint Skolem Extension & Smooth `p`-adic Hypersurface Lifting Theorem.**
For any finite set of primes `S` and any finite Galois avoidance extension `K / ℚ` inside a
characteristic-zero field `Ω` admitting square roots of positive integers, there exist `D > 0`
and `β ∈ Ω` (`β ^ 2 = D`) such that `E = ℚ⟮β⟯` satisfies:
1. `[E : ℚ] = 2`, `IsGalois ℚ E`, `E.LinearDisjoint K`, and
   `Nonempty (Gal(↥(E ⊔ K)/E) ≃* Gal(K/ℚ))`;
2. `IsLocallyTotallySplitIn (skolemQuadPoly D) ℚ_[p] {z : ℚ_[p] | ‖z‖ = 1}` for every `p ∈ S`;
3. For every `p ∈ S`, smooth `ℤ_[p]`-hypersurface point `ha : IsSmoothHypersurfacePoint g x₀ j`,
   precision `r ≥ 1`, field `L / ℚ_[p]`, embedding `ι_L : ↥E →ₐ[ℚ] L`, and `p^(-r)`-approximate
   `E`-point `x`, there exist `ι₀ : ↥E →ₐ[ℚ] ℚ_[p]` factoring `ι_L` and `y ∈ ℤ_[p]` yielding a
   smooth `ℚ_[p]`-point within `p^(-r)`. -/
theorem exists_disjoint_skolem_quad_and_smooth_hypersurface_lifts
    {Ω : Type*} [Field Ω] [CharZero Ω]
    (hΩ : ∀ n : ℕ, 0 < n → ∃ β : Ω, β ^ 2 = (n : Ω))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] [IsGalois ℚ K] :
    ∃ (D : ℕ) (β : Ω),
      0 < D ∧ β ^ 2 = (D : Ω) ∧
      Module.finrank ℚ (ℚ⟮β⟯ : IntermediateField ℚ Ω) = 2 ∧
      IsGalois ℚ (ℚ⟮β⟯ : IntermediateField ℚ Ω) ∧
      (ℚ⟮β⟯ : IntermediateField ℚ Ω).LinearDisjoint K ∧
      Nonempty (Gal(↥((ℚ⟮β⟯ : IntermediateField ℚ Ω) ⊔ K)/(ℚ⟮β⟯ : IntermediateField ℚ Ω)) ≃*
        Gal(K/ℚ)) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
        IsLocallyTotallySplitIn (skolemQuadPoly D) ℚ_[p] {z : ℚ_[p] | ‖z‖ = 1} ∧
        ∀ {m : ℕ} (g : MvPolynomial (Fin m) ℤ_[p]) (x₀ : Fin m → ℤ_[p]) (j : Fin m),
          IsSmoothHypersurfacePoint g x₀ j → ∀ {r : ℕ}, 1 ≤ r →
          ∀ (L : Type*) [Field L] [Algebra ℚ L] [Algebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L]
            (ι_L : (ℚ⟮β⟯ : IntermediateField ℚ Ω) →ₐ[ℚ] L)
            (x : Fin m → (ℚ⟮β⟯ : IntermediateField ℚ Ω)),
            (∀ ι₀ : (ℚ⟮β⟯ : IntermediateField ℚ Ω) →ₐ[ℚ] ℚ_[p],
              (IsScalarTower.toAlgHom ℚ ℚ_[p] L).comp ι₀ = ι_L →
              ∀ k : Fin m, k ≠ j → ‖ι₀ (x k) - (x₀ k : ℚ_[p])‖ < (p : ℝ) ^ (-(r : ℤ))) →
            ∃ (ι₀ : (ℚ⟮β⟯ : IntermediateField ℚ Ω) →ₐ[ℚ] ℚ_[p]) (y : ℤ_[p]),
              (IsScalarTower.toAlgHom ℚ ℚ_[p] L).comp ι₀ = ι_L ∧
              ‖(y : ℚ_[p]) - (x₀ j : ℚ_[p])‖ < (p : ℝ) ^ (-(r : ℤ)) ∧
              IsSmoothHypersurfacePoint (MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) g)
                (Function.update (fun k => ι₀ (x k)) j (y : ℚ_[p])) j) := by
  have ha_unit : ∀ p ∈ S, ¬ (p : ℤ) ∣ (1 : ℤ) := fun p hpS hdvd =>
    (hS p hpS).not_dvd_one (Int.ofNat_dvd.mp (by simpa using hdvd))
  obtain ⟨D, β, hD_pos, hβ_sq, _, hfin2, hgal, hdisj, hpadic⟩ :=
    exists_disjoint_quad_skolem_split hΩ S hS (fun _ => 1) ha_unit (fun _ => 0) K
  let E : IntermediateField ℚ Ω := ℚ⟮β⟯
  have _ : IsGalois ℚ E := hgal
  have _ : FiniteDimensional ℚ E :=
    (finrank_adjoin_sq_le_two (d := (D : ℚ)) (by simpa using hβ_sq)).1
  have hloc_split : ∀ (p : ℕ) [Fact p.Prime], p ∈ S →
      IsLocallyTotallySplitIn (skolemQuadPoly D) ℚ_[p] {z : ℚ_[p] | ‖z‖ = 1} :=
    fun p _ hpS =>
      isLocallyTotallySplitIn_skolemQuadPoly_of_padicQuadSplits p hD_pos (ha_unit p hpS)
        (hpadic p hpS).1
  have _ : Polynomial.IsSplittingField ℚ E (skolemQuadPoly D) :=
    isSplittingField_adjoin_sq_skolemQuadPoly hβ_sq
  refine ⟨D, β, hD_pos, hβ_sq, hfin2, hgal, hdisj,
    ⟨baseChangeRestrictEquiv E K hdisj⟩, ?_⟩
  intro p _ hpS
  refine ⟨hloc_split p hpS, ?_⟩
  intro m g x₀ j ha r hr L _ _ _ _ ι_L x hx
  obtain ⟨ι₀, y, hcomp, _, hy_rad, hsmooth_qp, _⟩ :=
    totallySplit_extension_approx_lifts_to_smooth_padic_point (hloc_split p hpS) ι_L g x₀ j ha
      hr x hx
  exact ⟨ι₀, y, hcomp, hy_rad, hsmooth_qp⟩

/-- **Iterated `2^m`-Degree Totally Real Abelian Galois Moret-Bailly Tower with Representation
Preservation.**
Constructs an explicit `2^m`-degree totally real multiquadratic abelian Galois extension
`M = IntermediateField.adjoin ℚ (Set.range β) ≤ ℝ` linearly disjoint from `K`, splitting
locally in `{z ∈ ℚ_[p] | ‖z‖ = 1}` at every `p ∈ S`, and preserving both the monoid-homomorphism
image and `Representation.IsIrreducible` of any `ρ : Representation k_coeff Gal(K/ℚ) V`. -/
theorem exists_real_multiquad_tower_disjoint_and_rep_preservation
    (m : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a : ℕ → ℤ) (ha : ∀ p ∈ S, ¬ (p : ℤ) ∣ a p) (k : ℕ → ℕ)
    (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {G k_coeff V : Type*} [Group G] [Field k_coeff] [AddCommGroup V] [Module k_coeff V]
    (φ : Gal(K/ℚ) →* G) (ρ : Representation k_coeff Gal(K/ℚ) V) :
    ∃ (D : Fin m → ℕ) (β : Fin m → ℝ),
      let M : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range β)
      (∀ i : Fin m, 0 < D i ∧ β i ^ 2 = (D i : ℝ)) ∧
      Module.finrank ℚ M = 2 ^ m ∧
      IsAbelianGalois ℚ M ∧
      M.LinearDisjoint K ∧
      (baseChangeHom M φ).range = φ.range ∧
      (Representation.IsIrreducible (baseChangeRep M ρ) ↔ Representation.IsIrreducible ρ) ∧
      (∀ (i : Fin m) (p : ℕ) [Fact p.Prime], p ∈ S →
        IsLocallyTotallySplitIn (skolemQuadPoly (D i)) ℚ_[p] {z : ℚ_[p] | ‖z‖ = 1}) := by
  obtain ⟨D, β, hDβ, _, hdeg, hab_gal, hdisj, _, hpadic⟩ :=
    exists_real_disjoint_multiquad_tower_skolem_split m S hS a ha k K
  refine ⟨D, β, hDβ, hdeg, hab_gal, hdisj,
    range_baseChangeHom_eq φ hdisj,
    isIrreducible_baseChangeRep_iff ρ hdisj, ?_⟩
  intro i p _ hpS
  exact isLocallyTotallySplitIn_skolemQuadPoly_of_padicQuadSplits p (hDβ i).1
    (ha p hpS) (hpadic i p hpS).1

end DisjointSkolemAndSmoothLifting

/-! ### 3. Unified Moret-Bailly Two-Prime Potential Automorphy Synthesis -/

section PotentialAutomorphySynthesis

universe u

/-- **Simultaneous Solvable Two-Prime Residual Avoidance & Matrix Image Preservation.**
When `L / F` contains `residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux` and is linearly disjoint from
`F' / F`, `F'` is linearly disjoint from the composite kernel field and any two matrix
representations `ρ_mat₁, ρ_mat₂` on `Gal(L/F)` simultaneously preserve their matrix images,
determinant characters, and irreducibilities upon restriction to `Gal(Ω/F')`. -/
theorem moretBailly_solvable_two_prime_image_preservation
    {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [FiniteDimensional F Ω] [IsGalois F Ω]
    {H₁ H₂ M_aux : Type u} [Group H₁] [Group H₂] [Group M_aux]
    (ρ_ker₁ : Gal(Ω/F) →* H₁) (ρ_ker₂ : Gal(Ω/F) →* H₂) (χ_aux : Gal(Ω/F) →* M_aux)
    {F' L : IntermediateField F Ω} [IsGalois F L]
    (hAvoid : residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux ≤ L)
    (hDisj : F'.LinearDisjoint L)
    {n₁ n₂ : Type u} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    (ρ_mat₁ : Gal(L/F) →* Matrix.GeneralLinearGroup n₁ k₁)
    (ρ_mat₂ : Gal(L/F) →* Matrix.GeneralLinearGroup n₂ k₂) :
    let π := IntermediateField.restrictRestrictAlgEquivMapHom F L F' Ω
    F'.LinearDisjoint (residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux) ∧
      (ρ_mat₁.comp π).range = ρ_mat₁.range ∧
      (ρ_mat₂.comp π).range = ρ_mat₂.range ∧
      (detCharacter (ρ_mat₁.comp π)).range = (detCharacter ρ_mat₁).range ∧
      (detCharacter (ρ_mat₂.comp π)).range = (detCharacter ρ_mat₂).range ∧
      (Representation.IsIrreducible (matrixRepresentation (ρ_mat₁.comp π)) ↔
        Representation.IsIrreducible (matrixRepresentation ρ_mat₁)) ∧
      (Representation.IsIrreducible (matrixRepresentation (ρ_mat₂.comp π)) ↔
        Representation.IsIrreducible (matrixRepresentation ρ_mat₂)) := by
  have _ : IsGalois F (residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux) :=
    isGalois_residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux
  have hInf : F' ⊓ residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left F' hAvoid).trans hDisj.inf_eq_bot.le)
  have hDisj_ker : F'.LinearDisjoint (residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux) :=
    linearDisjoint_of_inf_eq_bot_right hInf
  have hmat := simultaneous_linearDisjoint_matrix_preservation hDisj ρ_mat₁ ρ_mat₂
  exact ⟨hDisj_ker, hmat.1, hmat.2.1, hmat.2.2.1, hmat.2.2.2.1, hmat.2.2.2.2.1, hmat.2.2.2.2.2⟩

/-- **Unified Moret-Bailly / HSBT Solvable Two-Prime Potential Automorphy Synthesis.**
Let `F' / F` be a finite normal solvable extension inside a finite Galois extension `Ω / F`, and
let `L / F` be a Galois subextension containing `residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux` and
linearly disjoint from `F' / F`. For any two irreducible representations `τ₁, τ₂` of `Gal(L/F)`
such that `τ₂` has solvable image and coprime image order, and congruent family-fiber
`Gal(Ω/F')`-representations `r₁ ≃ restrictGalRep F' L τ₁`, `r₂ ≃ restrictGalRep F' L τ₂`,
restriction `Gal(Ω/F') →* Gal(L/F)` is surjective, `(L F') / L` is solvable, `r₁` and `r₂` are
irreducible with operator-image group isomorphisms `rᵢ.toHomUnits.range ≃* τᵢ.toHomUnits.range`,
and `r₂` inherits both `HasSolvableImage` and `HasCoprimeImageOrder`. -/
theorem moretBailly_solvable_two_prime_potential_automorphy
    {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [FiniteDimensional F Ω] [IsGalois F Ω]
    {H₁ H₂ M_aux : Type u} [Group H₁] [Group H₂] [Group M_aux]
    (ρ_ker₁ : Gal(Ω/F) →* H₁) (ρ_ker₂ : Gal(Ω/F) →* H₂) (χ_aux : Gal(Ω/F) →* M_aux)
    {F' L : IntermediateField F Ω} [Normal F F'] [IsGalois F L] [Group.IsSolvable Gal(F'/F)]
    (hAvoid : residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux ≤ L)
    (hDisj : F'.LinearDisjoint L)
    {k₁ k₂ V₁ V₂ W₁ W₂ : Type u} [Field k₁] [Field k₂]
    [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]
    [AddCommGroup W₁] [Module k₁ W₁] [AddCommGroup W₂] [Module k₂ W₂]
    (τ₁ : Representation k₁ Gal(L/F) V₁)
    (τ₂ : Representation k₂ Gal(L/F) V₂)
    (hIrr₁ : Representation.IsIrreducible τ₁) (hIrr₂ : Representation.IsIrreducible τ₂)
    (hSolv₂ : HasSolvableImage τ₂) (hCop₂ : HasCoprimeImageOrder τ₂)
    (r₁ : Representation k₁ Gal(Ω/F') W₁) (r₂ : Representation k₂ Gal(Ω/F') W₂)
    (e₁ : r₁.Equiv (restrictGalRep F' L τ₁))
    (e₂ : r₂.Equiv (restrictGalRep F' L τ₂)) :
    let π := IntermediateField.restrictRestrictAlgEquivMapHom F L F' Ω
    F'.LinearDisjoint (residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux) ∧
      Function.Surjective π ∧
      Group.IsSolvable Gal(compositumExtension L F'/L) ∧
      Representation.IsIrreducible r₁ ∧
      Representation.IsIrreducible r₂ ∧
      Nonempty (r₁.toHomUnits.range ≃* τ₁.toHomUnits.range) ∧
      Nonempty (r₂.toHomUnits.range ≃* τ₂.toHomUnits.range) ∧
      HasSolvableImage r₂ ∧
      HasCoprimeImageOrder r₂ := by
  have _ : IsGalois F (residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux) :=
    isGalois_residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux
  have hInf : F' ⊓ residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left F' hAvoid).trans hDisj.inf_eq_bot.le)
  have hDisj_ker : F'.LinearDisjoint (residualAvoidanceField ρ_ker₁ ρ_ker₂ χ_aux) :=
    linearDisjoint_of_inf_eq_bot_right hInf
  have hsurj := ambientGalRestrictHom_surjective (F' := F') (L := L) hDisj
  obtain ⟨hSolvComp, -, hr₁Irr, hr₂Irr, he₁, he₂, hr₂Solv, hr₂Cop⟩ :=
    taylor_hsbt_two_prime_congruence_bridge hDisj τ₁ τ₂ hIrr₁ hIrr₂ hSolv₂ hCop₂ r₁ r₂ e₁ e₂
  exact ⟨hDisj_ker, hsurj, hSolvComp, hr₁Irr, hr₂Irr, he₁, he₂, hr₂Solv, hr₂Cop⟩

/-- **Unconditional Skolem–Moret-Bailly Two-Prime Matrix & Character Preservation over `ℚ`.**
For any finite prime set `S`, unit residues `a`, precisions `k`, finite Galois extension
`L ≤ ℝ` of `ℚ`, two matrix representations `ρ₁, ρ₂` of `Gal(L/ℚ)`, and auxiliary character
`χ : Gal(L/ℚ) →* M_aux`, constructs a totally real quadratic Galois extension `E = ℚ(√D) ≤ ℝ`
linearly disjoint from `L` such that `skolemQuadPoly D` splits in `{z ∈ ℚ_[p] | ‖z‖ = 1}` at
every `p ∈ S` while `baseChangeHom E` simultaneously preserves the full images of `ρ₁`, `ρ₂`,
and `χ`. -/
theorem exists_real_skolem_disjoint_two_prime_matrix_preservation
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a : ℕ → ℤ) (ha : ∀ p ∈ S, ¬ (p : ℤ) ∣ a p) (k : ℕ → ℕ)
    (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    {n₁ n₂ k₁ k₂ M_aux : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    [Field k₁] [Field k₂] [Group M_aux]
    (ρ₁ : Gal(L/ℚ) →* Matrix.GeneralLinearGroup n₁ k₁)
    (ρ₂ : Gal(L/ℚ) →* Matrix.GeneralLinearGroup n₂ k₂)
    (χ : Gal(L/ℚ) →* M_aux) :
    ∃ D : ℕ,
      let E : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt D⟯
      0 < D ∧ IsGalois ℚ E ∧ E.LinearDisjoint L ∧
      (baseChangeHom E ρ₁).range = ρ₁.range ∧
      (baseChangeHom E ρ₂).range = ρ₂.range ∧
      (baseChangeHom E χ).range = χ.range ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
        IsLocallyTotallySplitIn (skolemQuadPoly D) ℚ_[p] {z : ℚ_[p] | ‖z‖ = 1}) := by
  obtain ⟨D, hD_pos, _, _, hgal, hdisj, _, hpadic⟩ :=
    exists_real_disjoint_quad_skolem_split S hS a ha k L
  let E : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt D⟯
  refine ⟨D, hD_pos, hgal, hdisj,
    range_baseChangeHom_eq ρ₁ hdisj,
    range_baseChangeHom_eq ρ₂ hdisj,
    range_baseChangeHom_eq χ hdisj, ?_⟩
  intro p _ hpS
  exact isLocallyTotallySplitIn_skolemQuadPoly_of_padicQuadSplits p hD_pos (ha p hpS)
    (hpadic p hpS).1

end PotentialAutomorphySynthesis

/-! ### 4. Concrete Arithmetic Witnesses and Five-Regime Sharpness Obstructions -/

section ConcreteWitnessesAndSharpness

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

local instance instFactPrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Concrete two-prime family `(3, 5)` on `Fin 2`. -/
def primePairThreeFive : Fin 2 → ℕ
  | 0 => 3
  | 1 => 5

@[simp]
theorem primePairThreeFive_zero : primePairThreeFive 0 = 3 :=
  rfl

@[simp]
theorem primePairThreeFive_one : primePairThreeFive 1 = 5 :=
  rfl

/-- Injectivity of `primePairThreeFive`. -/
theorem injective_primePairThreeFive : Function.Injective primePairThreeFive := by
  intro i j h
  fin_cases i
  · fin_cases j
    · rfl
    · cases h
  · fin_cases j
    · cases h
    · rfl

/-- Concrete rational root targets `±1` at `p = 3` and `±2` at `p = 5`. -/
def threeFiveQuadTargets : Fin 2 → Fin 2 → ℚ
  | 0 => ![1, -1]
  | 1 => ![2, -2]

@[simp]
theorem threeFiveQuadTargets_zero : threeFiveQuadTargets 0 = ![1, -1] :=
  rfl

@[simp]
theorem threeFiveQuadTargets_one : threeFiveQuadTargets 1 = ![2, -2] :=
  rfl

/-- Each target root pair in `threeFiveQuadTargets` is injective. -/
theorem injective_threeFiveQuadTargets (i : Fin 2) :
    Function.Injective (threeFiveQuadTargets i) := by
  intro j₁ j₂ h
  fin_cases i
  · fin_cases j₁
    · fin_cases j₂
      · rfl
      · norm_num [threeFiveQuadTargets] at h
    · fin_cases j₂
      · norm_num [threeFiveQuadTargets] at h
      · rfl
  · fin_cases j₁
    · fin_cases j₂
      · rfl
      · norm_num [threeFiveQuadTargets] at h
    · fin_cases j₂
      · norm_num [threeFiveQuadTargets] at h
      · rfl

/-- **Concrete Global Irreducible Quadratic Witness Simultaneously Krasner-Splitting at `3` and
`5`.**
There exists a monic irreducible separable quadratic `P ∈ ℚ[X]` that splits completely in `ℚ_[3]`
within `1/3` of `±1` and splits completely in `ℚ_[5]` within `1/5` of `±2`. -/
theorem exists_irreducible_quadratic_totallySplit_padic3_padic5 :
    ∃ P : Polynomial ℚ,
      P.Monic ∧ P.natDegree = 2 ∧ Irreducible P ∧ P.Separable ∧
      IsLocallyTotallySplitIn P ℚ_[3] (padicTargetBallUnion 3 ![1, -1] ((3 : ℝ)⁻¹)) ∧
      IsLocallyTotallySplitIn P ℚ_[5] (padicTargetBallUnion 5 ![2, -2] ((5 : ℝ)⁻¹)) := by
  let hp_inst : ∀ i : Fin 2, Fact (primePairThreeFive i).Prime := fun
    | 0 => ⟨by decide⟩
    | 1 => ⟨by decide⟩
  let radii : Fin 2 → ℝ := ![(3 : ℝ)⁻¹, (5 : ℝ)⁻¹]
  have hradii : ∀ i : Fin 2, 0 < radii i := fun i => by
    fin_cases i
    · norm_num [radii]
    · norm_num [radii]
  obtain ⟨P, hPm, hPd, hPi, hPsep, _, htot, _⟩ :=
    @exists_irreducible_monic_rat_krasner_totallySplit_at_primes.{0, 0, 0} (Fin 2) _
      primePairThreeFive hp_inst injective_primePairThreeFive 2 (by decide)
      threeFiveQuadTargets injective_threeFiveQuadTargets radii hradii
  exact ⟨P, hPm, hPd, hPi, hPsep, htot 0, htot 1⟩

/-- **Concrete Skolem–Weierstrass Synthesis Witness at `{7, 17}` and `5`-adic Smoothness.**
Combines the explicit `ℚ(√15)` disjoint Skolem splitting over `ℚ(√2, √3)` at `{7, 17}` with the
`5`-adic smooth Weierstrass curve Hensel neighborhood around `(1, 1)`. -/
theorem concrete_skolem_fifteen_disjoint_and_padic5_weierstrass_lift :
    (ℚ⟮Real.sqrt 15⟯ : IntermediateField ℚ ℝ).LinearDisjoint
      (IntermediateField.adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ)) ∧
      ((Polynomial.X : ℚ_[7][X]) ^ 2 - Polynomial.C (15 : ℚ_[7])).Splits ∧
      ((Polynomial.X : ℚ_[17][X]) ^ 2 - Polynomial.C (15 : ℚ_[17])).Splits ∧
      (∀ x₀ : ℤ_[5], ‖x₀ - 1‖ < (5 : ℝ) ^ (-(1 : ℤ)) →
        ∃ y : ℤ_[5], IsSmoothHypersurfacePoint (weierstrassCurvePoly ℤ_[5]) ![x₀, y] 1 ∧
          ‖y - 1‖ < (5 : ℝ) ^ (-(1 : ℤ))) := by
  have h15 := real_sqrt_fifteen_disjoint_and_splits_seven_seventeen
  refine ⟨h15.2.2.1, h15.2.2.2.1.splits_padic, h15.2.2.2.2.splits_padic, fun x₀ hx₀ => ?_⟩
  obtain ⟨y, hy_sm, hy_lt, _⟩ := weierstrass_padicInt5_hensel_neighborhood (le_refl 1) x₀ hx₀
  exact ⟨y, hy_sm, hy_lt⟩

/-- **Normality and Separability Sharpness Obstructions for Moret-Bailly Splitting.**
Exhibits counterexamples when normality (`E₁ ⊓ E₂ = ⊥` for non-normal cubics) or separability
(`inseparablePerturbThree k` over `ℚ_[3]`) is omitted. -/
theorem moretBailly_normality_and_separability_sharpness :
    (∃ E₁ E₂ : IntermediateField ℚ ℂ,
      Module.finrank ℚ E₁ = 3 ∧ Module.finrank ℚ E₂ = 3 ∧ E₁ ⊓ E₂ = ⊥ ∧
        ¬ E₁.LinearDisjoint E₂) ∧
    (Polynomial.X ^ 2 : Polynomial ℚ_[3]).Splits ∧
    (∀ k : ℕ, ¬ (inseparablePerturbThree k).Splits) := by
  obtain ⟨E₁, E₂, hd₁, hd₂, hinf, _, hndisj, _, _⟩ :=
    exists_separable_cubic_inf_eq_bot_not_linearDisjoint
  exact ⟨⟨E₁, E₂, hd₁, hd₂, hinf, hndisj⟩,
    inseparablePerturbThree_no_root.2.1, not_splits_inseparablePerturbThree⟩

/-- **Place-Inequivalence Sharpness Obstruction for Weak Approximation.**
Exhibits distinct equivalent archimedean absolute values `real` and `sqrtRatAbs` on `ℚ` admitting
no simultaneous `1/4`-approximation to `0` and `1`. -/
theorem moretBailly_place_inequivalence_sharpness :
    Rat.AbsoluteValue.real ≠ sqrtRatAbs ∧
    Rat.AbsoluteValue.real.IsEquiv sqrtRatAbs ∧
    ¬ ∃ x : ℚ, Rat.AbsoluteValue.real x < 1 / 4 ∧ sqrtRatAbs (x - 1) < 1 / 4 :=
  ⟨real_ne_sqrtRatAbs, real_isEquiv_sqrtRatAbs, not_exists_rat_real_sqrtRatAbs_approx_quarter⟩

/-- **Geometric & Representation-Theoretic Sharpness Obstructions for Potential Automorphy.**
Exhibits counterexamples when Jacobian smoothness (`singularConePoly ℚ_[3]` at `(0, 0)`) or
linear disjointness (restricting `s3Mod7Rep` to `dihedralThreeRotations`) is omitted. -/
theorem moretBailly_geometric_rep_sharpness_obstructions :
    (∀ k : ℕ, ‖((3 : ℚ_[3]) ^ k) - 0‖ = (3 : ℝ) ^ (-(k : ℤ)) ∧
      ¬ ∃ x₀ : ℚ_[3], MvPolynomial.eval ![x₀, (3 : ℚ_[3]) ^ k] (singularConePoly ℚ_[3]) = 0) ∧
    Representation.IsIrreducible s3Mod7Rep ∧
    Nat.card s3Mod7GLHom.range = 6 ∧
    Nat.card (s3Mod7GLHom.comp dihedralThreeRotations.subtype).range = 3 ∧
    ¬ Representation.IsIrreducible (s3Mod7Rep.comp dihedralThreeRotations.subtype) := by
  have hrot := not_isIrreducible_s3Mod7Rep_restrict_rotations
  exact ⟨singularCone_padic3_no_lift_pow_three,
    hrot.1, card_range_s3Mod7GLHom, hrot.2.1, hrot.2.2⟩

end ConcreteWitnessesAndSharpness

end NumberTheory.GaloisRepresentations.MoretBaillyExtension
