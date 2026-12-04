module

public import PaperLib.Analysis.OperatorAlgebraClassification.TorusChern

/-!
# Image of the Commutative Torus Chern Character

Computes the exact image of `torusChernHom Matrix.isAlternating_zero` on
`StarProjection.OrderedK0 (TorusModel n 0)`: naturality of `unitalConeIndexHom`, the exact Chern
character formula for the Bott-cone suspension map `bottConeMap`, and the characterization of the
Chern character range as the lattice `IsIntegralEvenForm` of integral even exterior forms.

## Main declarations

- `CStarAlgebra.unitalConeIndexHom_natural`, `CStarAlgebra.torusZeroSucc_loopStepIncl_eq_swap`,
  `CStarAlgebra.bottConeMap`, `CStarAlgebra.torusChernHom_bottConeMap`.
- `CStarAlgebra.IsIntegralEvenForm`, `CStarAlgebra.isIntegralEvenForm_zero`,
  `CStarAlgebra.isIntegralEvenForm_single_empty`,
  `CStarAlgebra.not_isIntegralEvenForm_half_single_empty`,
  `CStarAlgebra.not_isIntegralEvenForm_single_zero`, `CStarAlgebra.range_torusChernHom_zero`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Matrix Topology

namespace CStarAlgebra

section CommutativeChernImage

private def loopEvalAt {R : Type*} [CStarAlgebra R] (t : unitInterval) :
    UnitalLoop R →⋆ₐ[ℂ] R where
  toFun f := f.toContinuousMap t
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Naturality of `unitalConeIndexHom` with respect to unital $*$-algebra homomorphisms. -/
theorem unitalConeIndexHom_natural {R S : Type*} [CStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] [CStarAlgebra S] [PartialOrder S] [StarOrderedRing S]
    (φ : R →⋆ₐ[ℂ] S) (y : K1Group R) :
    StarProjection.OrderedK0.map (UnitalLoop.map φ) (unitalConeIndexHom R y) =
      unitalConeIndexHom S (K1Group.map φ y) := by
  refine K1Group.ind (fun {m} U ↦ ?_) y
  rw [unitalConeIndexHom_k1OfUnitary, K1Group.map_k1OfUnitary, unitalConeIndexHom_k1OfUnitary,
    map_sub, StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj]
  have hbott : (bottConeProj U).map (UnitalLoop.map φ) =
      bottConeProj (mapMatrixUnitary m φ U) := by
    refine Matrix.ext fun i j ↦ UnitalLoop.ext fun t ↦ ?_
    change φ (((bottConeProj U i j).toContinuousMap t)) =
      (bottConeProj (mapMatrixUnitary m φ U) i j).toContinuousMap t
    rw [bottConeProj_apply, bottConeProj_apply]
    have hmat := congrFun (congrFun (bottConeProjMat_map φ.toAlgHom
      (CStarMatrix.ofMatrix.symm (U : CStarMatrix (Fin m) (Fin m) R))
      (CStarMatrix.ofMatrix.symm (U : CStarMatrix (Fin m) (Fin m) R))ᴴ (t : ℝ)) i) j
    rw [Matrix.map_apply] at hmat
    change φ.toAlgHom _ = _
    rw [hmat]
    have hA : (CStarMatrix.ofMatrix.symm (U : CStarMatrix (Fin m) (Fin m) R)).map φ.toAlgHom =
        CStarMatrix.ofMatrix.symm (mapMatrixUnitary m φ U : CStarMatrix (Fin m) (Fin m) S) := by
      refine Matrix.ext fun a b ↦ rfl
    have hAh : (CStarMatrix.ofMatrix.symm (U : CStarMatrix (Fin m) (Fin m) R))ᴴ.map φ.toAlgHom =
        (CStarMatrix.ofMatrix.symm
          (mapMatrixUnitary m φ U : CStarMatrix (Fin m) (Fin m) S))ᴴ := by
      rw [← hA]; exact Matrix.ext fun a b ↦ map_star φ _
    rw [hA, hAh]
  have hstd : (stdScalarProj (UnitalLoop R) (m + m) m).map (UnitalLoop.map φ) =
      stdScalarProj (UnitalLoop S) (m + m) m :=
    map_stdScalarProj (UnitalLoop.map φ) (m + m) m
  congr 1
  · exact k0OfProj_eq_of_eq _ (bottConeProj_isStarProjection _) hbott
  · exact k0OfProj_eq_of_eq _ (isStarProjection_stdScalarProj _ _ _) hstd

/-- Swapping the last two coordinates relates `UnitalLoop.map (torusZeroStepIncl m)` to
`torusZeroStepIncl (m + 1)`. -/
lemma torusZeroSucc_loopStepIncl_eq_swap (m : ℕ) :
    (torusZeroSuccEquiv (m + 1)).symm.toStarAlgHom.comp
        ((UnitalLoop.map (torusZeroStepIncl m)).comp (torusZeroSuccEquiv m).toStarAlgHom) =
      (torusPermEquiv
        (Equiv.swap (Fin.natAdd m (0 : Fin 2)) (Fin.natAdd m (1 : Fin 2)))).toStarAlgHom.comp
        (torusZeroStepIncl (m + 1)) := by
  let σ : Equiv.Perm (Fin (m + 2)) :=
    Equiv.swap (Fin.natAdd m (0 : Fin 2)) (Fin.natAdd m (1 : Fin 2))
  refine torusModel_ext fun i ↦ ?_
  change (torusZeroSuccEquiv (m + 1)).symm
      (UnitalLoop.map (torusZeroStepIncl m) (torusZeroSuccEquiv m (torusGen (m + 1) 0 i))) =
    torusPermEquiv σ (torusZeroStepIncl (m + 1) (torusGen (m + 1) 0 i))
  rw [torusZeroStepIncl_gen, torusPermEquiv_gen]
  apply (torusZeroSuccEquiv (m + 1)).injective
  change torusZeroSuccEquiv (m + 1) ((torusZeroSuccEquiv (m + 1)).symm _) =
    torusZeroSuccEquiv (m + 1) _
  rw [(torusZeroSuccEquiv (m + 1)).apply_symm_apply]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [torusZeroSuccEquiv_gen_last]
    have hcast : (Fin.last m).castSucc = Fin.natAdd m (0 : Fin 2) := Fin.ext (by simp)
    have hlast : Fin.natAdd m (1 : Fin 2) = Fin.last (m + 1) := Fin.ext (by simp)
    have hσ : σ (Fin.last m).castSucc = Fin.last (m + 1) := by
      rw [hcast, ← hlast]; exact Equiv.swap_apply_left _ _
    rw [hσ, torusZeroSuccEquiv_gen_last]
    refine UnitalLoop.ext fun t ↦ ?_
    change torusZeroStepIncl m ((circlePhaseLoopUnitary (TorusModel m 0) :
        UnitalLoop (TorusModel m 0)).toContinuousMap t) =
      (circlePhaseLoopUnitary (TorusModel (m + 1) 0) :
        UnitalLoop (TorusModel (m + 1) 0)).toContinuousMap t
    have h1 : (circlePhaseLoopUnitary (TorusModel m 0) :
        UnitalLoop (TorusModel m 0)).toContinuousMap t = circlePhase (t : ℝ) • 1 := by
      simpa using circlePhaseLoopUnitary_zpow_apply (R := TorusModel m 0) 1 t
    have h2 : (circlePhaseLoopUnitary (TorusModel (m + 1) 0) :
        UnitalLoop (TorusModel (m + 1) 0)).toContinuousMap t = circlePhase (t : ℝ) • 1 := by
      simpa using circlePhaseLoopUnitary_zpow_apply (R := TorusModel (m + 1) 0) 1 t
    rw [h1, h2, map_smul, map_one]
  · rw [torusZeroSuccEquiv_gen_castSucc]
    have hne0 : j.castSucc.castSucc ≠ Fin.natAdd m (0 : Fin 2) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hne1 : j.castSucc.castSucc ≠ Fin.natAdd m (1 : Fin 2) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hσ : σ j.castSucc.castSucc = j.castSucc.castSucc :=
      Equiv.swap_apply_of_ne_of_ne hne0 hne1
    rw [hσ, torusZeroSuccEquiv_gen_castSucc]
    refine UnitalLoop.ext fun _ ↦ ?_
    change torusZeroStepIncl m (torusGen m 0 j : TorusModel m 0) = _
    exact torusZeroStepIncl_gen m j

/-- Two-dimensional Bott-cone suspension homomorphism
$K_0(A_0(\mathbb{T}^n)) \to K_0(A_0(\mathbb{T}^{n+2}))$. -/
noncomputable def bottConeMap (n : ℕ) :
    StarProjection.OrderedK0 (TorusModel n 0) →+ StarProjection.OrderedK0 (TorusModel (n + 2) 0) :=
  (StarProjection.OrderedK0.map (torusZeroSuccEquiv (n + 1)).symm.toStarAlgHom).comp
    ((unitalConeIndexHom (TorusModel (n + 1) 0)).comp
      ((K1Group.map (torusZeroSuccEquiv n).symm.toStarAlgHom).comp
        (unitalBottLoop (TorusModel n 0))))
private lemma exists_torusEmbedLeft (n₁ n₂ : ℕ) :
    ∃ φ : TorusModel n₁ 0 →⋆ₐ[ℂ] TorusModel (n₁ + n₂) 0,
      ∀ a : Fin n₁, φ (torusGen n₁ 0 a : TorusModel n₁ 0) =
        (torusGen (n₁ + n₂) 0 (Fin.castAdd n₂ a) : TorusModel (n₁ + n₂) 0) :=
  torusModel_exists_lift Matrix.isAlternating_zero
    (fun a ↦ torusGen (n₁ + n₂) 0 (Fin.castAdd n₂ a)) fun a b ↦ by
      simpa [torusPhase_zero] using torusGen_twist
        (Matrix.isAlternating_zero (I := Fin (n₁ + n₂)) (R := ℝ))
        (Fin.castAdd n₂ a) (Fin.castAdd n₂ b)
private noncomputable def torusEmbedLeft (n₁ n₂ : ℕ) :
    TorusModel n₁ 0 →⋆ₐ[ℂ] TorusModel (n₁ + n₂) 0 :=
  (exists_torusEmbedLeft n₁ n₂).choose
private lemma torusEmbedLeft_gen (n₁ n₂ : ℕ) (a : Fin n₁) :
    torusEmbedLeft n₁ n₂ (torusGen n₁ 0 a : TorusModel n₁ 0) =
      (torusGen (n₁ + n₂) 0 (Fin.castAdd n₂ a) : TorusModel (n₁ + n₂) 0) :=
  (exists_torusEmbedLeft n₁ n₂).choose_spec a
private lemma exists_torusEmbedRight (n₁ n₂ : ℕ) :
    ∃ φ : TorusModel n₂ 0 →⋆ₐ[ℂ] TorusModel (n₁ + n₂) 0,
      ∀ b : Fin n₂, φ (torusGen n₂ 0 b : TorusModel n₂ 0) =
        (torusGen (n₁ + n₂) 0 (Fin.natAdd n₁ b) : TorusModel (n₁ + n₂) 0) :=
  torusModel_exists_lift Matrix.isAlternating_zero
    (fun b ↦ torusGen (n₁ + n₂) 0 (Fin.natAdd n₁ b)) fun a b ↦ by
      simpa [torusPhase_zero] using torusGen_twist
        (Matrix.isAlternating_zero (I := Fin (n₁ + n₂)) (R := ℝ))
        (Fin.natAdd n₁ a) (Fin.natAdd n₁ b)
private noncomputable def torusEmbedRight (n₁ n₂ : ℕ) :
    TorusModel n₂ 0 →⋆ₐ[ℂ] TorusModel (n₁ + n₂) 0 :=
  (exists_torusEmbedRight n₁ n₂).choose
private lemma torusEmbedRight_gen (n₁ n₂ : ℕ) (b : Fin n₂) :
    torusEmbedRight n₁ n₂ (torusGen n₂ 0 b : TorusModel n₂ 0) =
      (torusGen (n₁ + n₂) 0 (Fin.natAdd n₁ b) : TorusModel (n₁ + n₂) 0) :=
  (exists_torusEmbedRight n₁ n₂).choose_spec b
private lemma torusEmbedLeft_weylBasis (n₁ n₂ : ℕ) (k : Fin n₁ → ℤ) :
    torusEmbedLeft n₁ n₂ (weylBasis n₁ 0 k) = weylBasis (n₁ + n₂) 0 (Fin.append k 0) := by
  have hS : ∀ S : Finset (Fin n₁),
      torusEmbedLeft n₁ n₂ (weylBasis n₁ 0 fun a ↦ if a ∈ S then k a else 0) =
        weylBasis (n₁ + n₂) 0 (Fin.append (fun a ↦ if a ∈ S then k a else 0) 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h1 : (fun _ : Fin n₁ ↦ (0 : ℤ)) = 0 := rfl
      have h2 : Fin.append (0 : Fin n₁ → ℤ) (0 : Fin n₂ → ℤ) = 0 := funext fun i ↦
        Fin.addCases (fun _ ↦ by simp [Fin.append_left]) (fun _ ↦ by simp [Fin.append_right]) i
      simp [h1, h2, weylBasis_zero]
    | @insert a S ha ih =>
      have hl : (fun x : Fin n₁ ↦ if x ∈ insert a S then k x else 0) =
          Pi.single a (k a) + fun x ↦ if x ∈ S then k x else 0 := by
        ext x; simp only [Pi.add_apply, Finset.mem_insert, Pi.single_apply]
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · simp [hxa]
      have hr : Fin.append (fun x : Fin n₁ ↦ if x ∈ insert a S then k x else 0) (0 : Fin n₂ → ℤ) =
          Pi.single (Fin.castAdd n₂ a) (k a) +
            Fin.append (fun x : Fin n₁ ↦ if x ∈ S then k x else 0) 0 := by
        ext i
        refine Fin.addCases (fun x ↦ ?_) (fun b ↦ ?_) i
        · simp only [Pi.add_apply, Fin.append_left, Finset.mem_insert, Pi.single_apply]
          by_cases hxa : x = a
          · subst hxa; simp [ha]
          · have hne : Fin.castAdd n₂ x ≠ Fin.castAdd n₂ a := fun h ↦
              hxa (Fin.castAdd_injective n₁ n₂ h)
            simp [hxa, hne]
        · have hne : Fin.natAdd n₁ b ≠ Fin.castAdd n₂ a := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [Pi.add_apply, Fin.append_right, Pi.single_eq_of_ne hne]
      rw [hr, hl, ← weylBasis_zero_mat_mul, ← weylBasis_zero_mat_mul, map_mul, ih]
      congr 1
      rw [weylBasis_zero_mat_single, weylBasis_zero_mat_single]
      have hu : Unitary.mapStarAlgHom (torusEmbedLeft n₁ n₂) (torusGen n₁ 0 a) =
          torusGen (n₁ + n₂) 0 (Fin.castAdd n₂ a) := Subtype.ext (torusEmbedLeft_gen n₁ n₂ a)
      have hz : Unitary.mapStarAlgHom (torusEmbedLeft n₁ n₂) (torusGen n₁ 0 a ^ k a) =
          torusGen (n₁ + n₂) 0 (Fin.castAdd n₂ a) ^ k a := by rw [map_zpow, hu]
      exact congrArg Subtype.val hz
  have huniv := hS Finset.univ
  have h1 : (fun a : Fin n₁ ↦ if a ∈ (Finset.univ : Finset (Fin n₁)) then k a else 0) = k :=
    funext fun _ ↦ by simp
  rwa [h1] at huniv
private lemma torusEmbedRight_weylBasis (n₁ n₂ : ℕ) (k : Fin n₂ → ℤ) :
    torusEmbedRight n₁ n₂ (weylBasis n₂ 0 k) = weylBasis (n₁ + n₂) 0 (Fin.append 0 k) := by
  have hS : ∀ S : Finset (Fin n₂),
      torusEmbedRight n₁ n₂ (weylBasis n₂ 0 fun b ↦ if b ∈ S then k b else 0) =
        weylBasis (n₁ + n₂) 0 (Fin.append 0 (fun b ↦ if b ∈ S then k b else 0)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h1 : (fun _ : Fin n₂ ↦ (0 : ℤ)) = 0 := rfl
      have h2 : Fin.append (0 : Fin n₁ → ℤ) (0 : Fin n₂ → ℤ) = 0 := funext fun i ↦
        Fin.addCases (fun _ ↦ by simp [Fin.append_left]) (fun _ ↦ by simp [Fin.append_right]) i
      simp [h1, h2, weylBasis_zero]
    | @insert b S hb ih =>
      have hl : (fun y : Fin n₂ ↦ if y ∈ insert b S then k y else 0) =
          Pi.single b (k b) + fun y ↦ if y ∈ S then k y else 0 := by
        ext y; simp only [Pi.add_apply, Finset.mem_insert, Pi.single_apply]
        by_cases hyb : y = b
        · subst hyb; simp [hb]
        · simp [hyb]
      have hr : Fin.append (0 : Fin n₁ → ℤ) (fun y : Fin n₂ ↦ if y ∈ insert b S then k y else 0) =
          Pi.single (Fin.natAdd n₁ b) (k b) +
            Fin.append 0 (fun y : Fin n₂ ↦ if y ∈ S then k y else 0) := by
        ext i
        refine Fin.addCases (fun a ↦ ?_) (fun y ↦ ?_) i
        · have hne : Fin.castAdd n₂ a ≠ Fin.natAdd n₁ b := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [Pi.add_apply, Fin.append_left, Pi.single_eq_of_ne hne]
        · simp only [Pi.add_apply, Fin.append_right, Finset.mem_insert, Pi.single_apply]
          by_cases hyb : y = b
          · subst hyb; simp [hb]
          · have hne : Fin.natAdd n₁ y ≠ Fin.natAdd n₁ b := fun h ↦
              hyb (Fin.natAdd_injective n₂ n₁ h)
            simp [hyb, hne]
      rw [hr, hl, ← weylBasis_zero_mat_mul, ← weylBasis_zero_mat_mul, map_mul, ih]
      congr 1
      rw [weylBasis_zero_mat_single, weylBasis_zero_mat_single]
      have hu : Unitary.mapStarAlgHom (torusEmbedRight n₁ n₂) (torusGen n₂ 0 b) =
          torusGen (n₁ + n₂) 0 (Fin.natAdd n₁ b) := Subtype.ext (torusEmbedRight_gen n₁ n₂ b)
      have hz : Unitary.mapStarAlgHom (torusEmbedRight n₁ n₂) (torusGen n₂ 0 b ^ k b) =
          torusGen (n₁ + n₂) 0 (Fin.natAdd n₁ b) ^ k b := by rw [map_zpow, hu]
      exact congrArg Subtype.val hz
  have huniv := hS Finset.univ
  have h1 : (fun b : Fin n₂ ↦ if b ∈ (Finset.univ : Finset (Fin n₂)) then k b else 0) = k :=
    funext fun _ ↦ by simp
  rwa [h1] at huniv
private lemma torusEmbedLeft_smoothToTorusModel (n₁ n₂ : ℕ) (f : SmoothTorus n₁ 0) :
    torusEmbedLeft n₁ n₂ (smoothToTorusModel Matrix.isAlternating_zero f) =
      smoothToTorusModel Matrix.isAlternating_zero (smoothEmbedLeft n₁ n₂ f) := by
  rw [smoothToTorusModel_apply, smoothToTorusModel_apply]
  have hsum : Summable fun k : Fin n₁ → ℤ ↦ f.coeff k • weylBasis n₁ 0 k :=
    Summable.of_norm ((f.summable_norm_coeff).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_weylBasis_le_one n₁ 0 k)))
  have hcont : Continuous (torusEmbedLeft n₁ n₂) := continuous_of_starAlgHom (torusEmbedLeft n₁ n₂)
  have hmap := (hsum.hasSum.map (torusEmbedLeft n₁ n₂).toAddMonoidHom hcont).tsum_eq.symm
  change (torusEmbedLeft n₁ n₂).toAddMonoidHom (∑' k, f.coeff k • weylBasis n₁ 0 k) = _
  rw [hmap]
  let ι : (Fin n₁ → ℤ) → (Fin (n₁ + n₂) → ℤ) := fun k ↦ Fin.append k 0
  have hι_inj : Function.Injective ι := fun k₁ k₂ h ↦ funext fun a ↦ by
    simpa [ι, Fin.append_left] using congrFun h (Fin.castAdd n₂ a)
  have hsupp : Function.support (fun k : Fin (n₁ + n₂) → ℤ ↦
      (smoothEmbedLeft n₁ n₂ f).coeff k • weylBasis (n₁ + n₂) 0 k) ⊆ Set.range ι := fun k hk ↦ by
    by_contra hnot
    have hnz : ¬ ∀ b : Fin n₂, k (Fin.natAdd n₁ b) = 0 := fun hall ↦ hnot
      ⟨fun a ↦ k (Fin.castAdd n₂ a), funext fun i ↦ by
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · simp [ι, Fin.append_left]
        · simp [ι, Fin.append_right, hall b]⟩
    exact hk (by simp [hnz])
  rw [← Function.Injective.tsum_eq hι_inj hsupp]
  refine tsum_congr fun k ↦ ?_
  have h0 : ∀ b : Fin n₂, ι k (Fin.natAdd n₁ b) = 0 := fun b ↦ by simp [ι, Fin.append_right]
  have hL : (fun a ↦ ι k (Fin.castAdd n₂ a)) = k := funext fun a ↦ by simp [ι, Fin.append_left]
  change torusEmbedLeft n₁ n₂ (f.coeff k • weylBasis n₁ 0 k) =
    (smoothEmbedLeft n₁ n₂ f).coeff (ι k) • weylBasis (n₁ + n₂) 0 (ι k)
  rw [map_smul, smoothEmbedLeft_coeff, hL, torusEmbedLeft_weylBasis]
  simp only [h0, implies_true, ↓reduceIte]; rfl
private lemma torusEmbedRight_smoothToTorusModel (n₁ n₂ : ℕ) (g : SmoothTorus n₂ 0) :
    torusEmbedRight n₁ n₂ (smoothToTorusModel Matrix.isAlternating_zero g) =
      smoothToTorusModel Matrix.isAlternating_zero (smoothEmbedRight n₁ n₂ g) := by
  rw [smoothToTorusModel_apply, smoothToTorusModel_apply]
  have hsum : Summable fun k : Fin n₂ → ℤ ↦ g.coeff k • weylBasis n₂ 0 k :=
    Summable.of_norm ((g.summable_norm_coeff).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_weylBasis_le_one n₂ 0 k)))
  have hcont : Continuous (torusEmbedRight n₁ n₂) :=
    continuous_of_starAlgHom (torusEmbedRight n₁ n₂)
  have hmap := (hsum.hasSum.map (torusEmbedRight n₁ n₂).toAddMonoidHom hcont).tsum_eq.symm
  change (torusEmbedRight n₁ n₂).toAddMonoidHom (∑' k, g.coeff k • weylBasis n₂ 0 k) = _
  rw [hmap]
  let ι : (Fin n₂ → ℤ) → (Fin (n₁ + n₂) → ℤ) := fun k ↦ Fin.append 0 k
  have hι_inj : Function.Injective ι := fun k₁ k₂ h ↦ funext fun b ↦ by
    simpa [ι, Fin.append_right] using congrFun h (Fin.natAdd n₁ b)
  have hsupp : Function.support (fun k : Fin (n₁ + n₂) → ℤ ↦
      (smoothEmbedRight n₁ n₂ g).coeff k • weylBasis (n₁ + n₂) 0 k) ⊆ Set.range ι := fun k hk ↦ by
    by_contra hnot
    have hnz : ¬ ∀ a : Fin n₁, k (Fin.castAdd n₂ a) = 0 := fun hall ↦ hnot
      ⟨fun b ↦ k (Fin.natAdd n₁ b), funext fun i ↦ by
        refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
        · simp [ι, Fin.append_left, hall a]
        · simp [ι, Fin.append_right]⟩
    exact hk (by simp [hnz])
  rw [← Function.Injective.tsum_eq hι_inj hsupp]
  refine tsum_congr fun k ↦ ?_
  have h0 : ∀ a : Fin n₁, ι k (Fin.castAdd n₂ a) = 0 := fun a ↦ by simp [ι, Fin.append_left]
  have hR : (fun b ↦ ι k (Fin.natAdd n₁ b)) = k := funext fun b ↦ by simp [ι, Fin.append_right]
  change torusEmbedRight n₁ n₂ (g.coeff k • weylBasis n₂ 0 k) =
    (smoothEmbedRight n₁ n₂ g).coeff (ι k) • weylBasis (n₁ + n₂) 0 (ι k)
  rw [map_smul, smoothEmbedRight_coeff, hR, torusEmbedRight_weylBasis]
  simp only [h0, implies_true, ↓reduceIte]; rfl
private noncomputable def torusEvalPair (n : ℕ) (t₁ t₂ : unitInterval) :
    TorusModel (n + 2) 0 →⋆ₐ[ℂ] TorusModel n 0 :=
  (loopEvalAt t₁).comp ((torusZeroSuccEquiv n).toStarAlgHom.comp
    ((loopEvalAt t₂).comp (torusZeroSuccEquiv (n + 1)).toStarAlgHom))
private noncomputable def torusEvalPair0 (t₁ t₂ : unitInterval) :
    TorusModel 2 0 →⋆ₐ[ℂ] ℂ :=
  torusEvalPair 0 t₁ t₂
private lemma torusEvalPair_injective {n : ℕ} {x y : TorusModel (n + 2) 0}
    (h : ∀ t₁ t₂ : unitInterval, torusEvalPair n t₁ t₂ x = torusEvalPair n t₁ t₂ y) : x = y := by
  apply (torusZeroSuccEquiv (n + 1)).injective
  refine UnitalLoop.ext fun t₂ ↦ ?_
  apply (torusZeroSuccEquiv n).injective
  refine UnitalLoop.ext fun t₁ ↦ h t₁ t₂
private lemma torusEvalPair_embedLeft (n : ℕ) (t₁ t₂ : unitInterval) :
    (torusEvalPair n t₁ t₂).comp (torusEmbedLeft n 2) = StarAlgHom.id ℂ (TorusModel n 0) := by
  refine torusModel_ext fun a ↦ ?_
  change torusEvalPair n t₁ t₂ (torusEmbedLeft n 2 (torusGen n 0 a)) = (torusGen n 0 a : _)
  rw [torusEmbedLeft_gen]
  have hca : Fin.castAdd 2 a = a.castSucc.castSucc := rfl
  rw [hca]
  change ((torusZeroSuccEquiv n
    ((torusZeroSuccEquiv (n + 1) (torusGen (n + 2) 0 a.castSucc.castSucc)).toContinuousMap
      t₂)).toContinuousMap t₁) = _
  rw [torusZeroSuccEquiv_gen_castSucc]
  change ((torusZeroSuccEquiv n (torusGen (n + 1) 0 a.castSucc)).toContinuousMap t₁) = _
  rw [torusZeroSuccEquiv_gen_castSucc]
  rfl
private def complexToStarAlgHom (R : Type*) [CStarAlgebra R] : ℂ →⋆ₐ[ℂ] R where
  toFun c := c • (1 : R)
  map_one' := one_smul ℂ (1 : R)
  map_mul' a b := by rw [smul_mul_smul_comm, mul_one]
  map_zero' := zero_smul ℂ (1 : R)
  map_add' a b := add_smul a b (1 : R)
  commutes' c := (Algebra.algebraMap_eq_smul_one c).symm
  map_star' c := by rw [star_smul, star_one]
private lemma torusEvalPair_embedRight (n : ℕ) (t₁ t₂ : unitInterval) :
    (torusEvalPair n t₁ t₂).comp (torusEmbedRight n 2) =
      (complexToStarAlgHom (TorusModel n 0)).comp (torusEvalPair0 t₁ t₂) := by
  refine torusModel_ext fun b ↦ ?_
  change torusEvalPair n t₁ t₂ (torusEmbedRight n 2 (torusGen 2 0 b)) =
    complexToStarAlgHom (TorusModel n 0) (torusEvalPair0 t₁ t₂ (torusGen 2 0 b))
  rw [torusEmbedRight_gen]
  fin_cases b
  · dsimp only
    have h0n : Fin.natAdd n (0 : Fin 2) = (Fin.last n).castSucc := Fin.ext (by simp)
    rw [show Fin.natAdd n ⟨0, by decide⟩ = (Fin.last n).castSucc from h0n]
    change (torusZeroSuccEquiv n ((torusZeroSuccEquiv (n + 1)
        (torusGen (n + 2) 0 (Fin.last n).castSucc)).toContinuousMap t₂)).toContinuousMap t₁ =
      complexToStarAlgHom (TorusModel n 0) ((torusZeroSuccEquiv 0 ((torusZeroSuccEquiv 1
        (torusGen 2 0 (Fin.last 0).castSucc)).toContinuousMap t₂)).toContinuousMap t₁)
    rw [torusZeroSuccEquiv_gen_castSucc, torusZeroSuccEquiv_gen_castSucc]
    change (torusZeroSuccEquiv n (torusGen (n + 1) 0 (Fin.last n))).toContinuousMap t₁ =
      complexToStarAlgHom (TorusModel n 0)
        ((torusZeroSuccEquiv 0 (torusGen 1 0 (Fin.last 0))).toContinuousMap t₁)
    rw [torusZeroSuccEquiv_gen_last, torusZeroSuccEquiv_gen_last]
    have h1 : (circlePhaseLoop (TorusModel n 0)).toContinuousMap t₁ = circlePhase (t₁ : ℝ) • 1 := by
      simpa using circlePhaseLoopUnitary_zpow_apply (R := TorusModel n 0) 1 t₁
    have h2 :
        ((circlePhaseLoop (TorusModel 0 0)).toContinuousMap t₁ : ℂ) = circlePhase (t₁ : ℝ) := by
      have h := circlePhaseLoopUnitary_zpow_apply (R := TorusModel 0 0) 1 t₁
      rw [zpow_one, zpow_one] at h
      change ((circlePhaseLoop (TorusModel 0 0)).toContinuousMap t₁ : ℂ) =
        circlePhase (t₁ : ℝ) • (1 : ℂ) at h
      simpa [smul_eq_mul] using h
    exact h1.trans (congrArg (complexToStarAlgHom (TorusModel n 0)) h2).symm
  · dsimp only
    have h1n : Fin.natAdd n (1 : Fin 2) = Fin.last (n + 1) := Fin.ext (by simp)
    rw [show Fin.natAdd n ⟨1, by decide⟩ = Fin.last (n + 1) from h1n]
    change (torusZeroSuccEquiv n ((torusZeroSuccEquiv (n + 1)
        (torusGen (n + 2) 0 (Fin.last (n + 1)))).toContinuousMap t₂)).toContinuousMap t₁ =
      complexToStarAlgHom (TorusModel n 0) ((torusZeroSuccEquiv 0 ((torusZeroSuccEquiv 1
        (torusGen 2 0 (Fin.last 1))).toContinuousMap t₂)).toContinuousMap t₁)
    rw [torusZeroSuccEquiv_gen_last, torusZeroSuccEquiv_gen_last]
    have h1 : (circlePhaseLoop (TorusModel (n + 1) 0)).toContinuousMap t₂ =
        circlePhase (t₂ : ℝ) • 1 := by
      simpa using circlePhaseLoopUnitary_zpow_apply (R := TorusModel (n + 1) 0) 1 t₂
    have h2 : (circlePhaseLoop (TorusModel 1 0)).toContinuousMap t₂ = circlePhase (t₂ : ℝ) • 1 := by
      simpa using circlePhaseLoopUnitary_zpow_apply (R := TorusModel 1 0) 1 t₂
    have hL : (torusZeroSuccEquiv n ((circlePhaseLoop (TorusModel (n + 1) 0)).toContinuousMap
        t₂)).toContinuousMap t₁ = circlePhase (t₂ : ℝ) • (1 : TorusModel n 0) := by
      rw [h1, map_smul, map_one]; rfl
    have hR : ((torusZeroSuccEquiv 0 ((circlePhaseLoop (TorusModel 1 0)).toContinuousMap
        t₂)).toContinuousMap t₁ : ℂ) = circlePhase (t₂ : ℝ) := by
      rw [h2, map_smul, map_one]; change circlePhase (t₂ : ℝ) • (1 : ℂ) = _; simp
    exact hL.trans (congrArg (complexToStarAlgHom (TorusModel n 0)) hR).symm
private lemma torusEvalPair0_bottSmoothProj (t₁ t₂ : unitInterval) :
    let z := circlePhase (t₁ : ℝ); let zb := star (circlePhase (t₁ : ℝ))
    (bottSmoothProj.map ((torusEvalPair0 t₁ t₂).comp
      (smoothToTorusModel Matrix.isAlternating_zero))) =
      ![![1 + (bottF1 (t₂ : ℝ) : ℂ) * (z + zb - 2),
          (bottF2 (t₂ : ℝ) : ℂ) * (1 - z) + (bottF3 (t₂ : ℝ) : ℂ) * (zb - 1)],
        ![(bottF2 (t₂ : ℝ) : ℂ) * (1 - zb) + (bottF3 (t₂ : ℝ) : ℂ) * (z - 1),
          (bottF1 (t₂ : ℝ) : ℂ) * (2 - z - zb)]] := by
  intro z zb
  let ψ : TorusModel 1 0 →⋆ₐ[ℂ] ℂ := (loopEvalAt t₁).comp (torusZeroSuccEquiv 0).toStarAlgHom
  have hψu : ψ (torusGen 1 0 0 : TorusModel 1 0) = z := by
    change (torusZeroSuccEquiv 0 (torusGen 1 0 (Fin.last 0))).toContinuousMap t₁ = z
    rw [torusZeroSuccEquiv_gen_last]
    have h := circlePhaseLoopUnitary_zpow_apply (R := TorusModel 0 0) 1 t₁
    rw [zpow_one, zpow_one] at h
    change ((circlePhaseLoop (TorusModel 0 0)).toContinuousMap t₁ : ℂ) =
      circlePhase (t₁ : ℝ) • (1 : ℂ) at h
    simpa [z, smul_eq_mul] using h
  have hψus : ψ (star (torusGen 1 0 0 : TorusModel 1 0)) = zb := by rw [map_star, hψu]
  refine Matrix.ext fun a b ↦ ?_
  have hloop := congrFun (congrFun bottSmoothProj_image_eq_bottConeProj a) b
  rw [Matrix.map_apply] at hloop
  have hev := congrArg (fun f : UnitalLoop (TorusModel 1 0) ↦ ψ (f.toContinuousMap t₂)) hloop
  change ψ ((smoothTorus2ToLoop (bottSmoothProj a b)).toContinuousMap t₂) = _
  rw [hev, bottConeProj_apply, bottConeProjMat_eq]
  fin_cases a <;> fin_cases b
  · change ψ (block2x2 _ _ _ _ (Fin.castAdd 1 0) (Fin.castAdd 1 0)) = _
    rw [block2x2_castAdd_castAdd]
    change ψ (1 + (bottF1 (t₂ : ℝ) : ℂ) • ((torusGen 1 0 0 : TorusModel 1 0) +
      star (torusGen 1 0 0 : TorusModel 1 0) - (2 : ℂ) • 1)) = _
    simp only [map_add, map_sub, map_smul, map_one, hψu, hψus, smul_eq_mul, mul_one]; rfl
  · change ψ (block2x2 _ _ _ _ (Fin.castAdd 1 0) ((0 : Fin 1).addNat 1)) = _
    rw [block2x2_castAdd_natAdd]
    change ψ ((bottF2 (t₂ : ℝ) : ℂ) • (1 - (torusGen 1 0 0 : TorusModel 1 0)) +
      (bottF3 (t₂ : ℝ) : ℂ) • (star (torusGen 1 0 0 : TorusModel 1 0) - 1)) = _
    simp only [map_add, map_sub, map_smul, map_one, hψu, hψus, smul_eq_mul]; rfl
  · change ψ (block2x2 _ _ _ _ ((0 : Fin 1).addNat 1) (Fin.castAdd 1 0)) = _
    rw [block2x2_natAdd_castAdd]
    change ψ ((bottF2 (t₂ : ℝ) : ℂ) • (1 - star (torusGen 1 0 0 : TorusModel 1 0)) +
      (bottF3 (t₂ : ℝ) : ℂ) • ((torusGen 1 0 0 : TorusModel 1 0) - 1)) = _
    simp only [map_add, map_sub, map_smul, map_one, hψu, hψus, smul_eq_mul]; rfl
  · change ψ (block2x2 _ _ _ _ ((0 : Fin 1).addNat 1) ((0 : Fin 1).addNat 1)) = _
    rw [block2x2_natAdd_natAdd]
    change ψ ((bottF1 (t₂ : ℝ) : ℂ) • ((2 : ℂ) • 1 - (torusGen 1 0 0 : TorusModel 1 0) -
      star (torusGen 1 0 0 : TorusModel 1 0))) = _
    simp only [map_sub, map_smul, map_one, hψu, hψus, smul_eq_mul, mul_one]; rfl
private lemma natAdd_eq_addNat (m : ℕ) (i : Fin m) : Fin.natAdd m i = i.addNat m :=
  Fin.ext (Nat.add_comm m i.val)
private noncomputable def smoothTensorLeft (n m : ℕ) :
    Matrix (Fin m) (Fin m) (SmoothTorus n 0) →ₐ[ℂ]
      Matrix (Fin (m + m)) (Fin (m + m)) (SmoothTorus (n + 2) 0) where
  toFun X := block2x2 (X.map (smoothEmbedLeft n 2)) 0 0 (X.map (smoothEmbedLeft n 2))
  map_one' := by
    have h1 : (1 : Matrix (Fin m) (Fin m) (SmoothTorus n 0)).map (smoothEmbedLeft n 2) = 1 :=
      Matrix.map_one (smoothEmbedLeft n 2) (map_zero _) (map_one _)
    rw [h1, block2x2_one]
  map_mul' X Y := by
    have hmul : (X * Y).map (smoothEmbedLeft n 2) =
        X.map (smoothEmbedLeft n 2) * Y.map (smoothEmbedLeft n 2) := by
      refine Matrix.ext fun i j ↦ ?_; simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hmul, block2x2_mul]; simp
  map_zero' := by
    refine Matrix.ext fun i j ↦ ?_
    refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) j)
      (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) j) i <;>
      simp [block2x2_castAdd_castAdd, block2x2_castAdd_natAdd,
        block2x2_natAdd_castAdd, block2x2_natAdd_natAdd]
  map_add' X Y := by
    refine Matrix.ext fun i j ↦ ?_
    refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) j)
      (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) j) i <;>
      simp [block2x2_castAdd_castAdd, block2x2_castAdd_natAdd,
        block2x2_natAdd_castAdd, block2x2_natAdd_natAdd, map_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have h1 : ((c • (1 : Matrix (Fin m) (Fin m) (SmoothTorus n 0))).map
        (smoothEmbedLeft n 2)) = c • 1 := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_zero]
      split_ifs <;> simp
    rw [h1]
    refine Matrix.ext fun i j ↦ ?_
    refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) j)
      (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) j) i
    · simp only [block2x2_castAdd_castAdd, Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_zero]
      have hiff : Fin.castAdd m a = Fin.castAdd m b ↔ a = b :=
        ⟨@Fin.castAdd_injective m m a b, congrArg _⟩
      simp only [hiff]
    · have hne : Fin.castAdd m a ≠ b.addNat m := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [block2x2_castAdd_natAdd, hne]
    · have hne : a.addNat m ≠ Fin.castAdd m b := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [block2x2_natAdd_castAdd, hne]
    · simp only [natAdd_eq_addNat, block2x2_natAdd_natAdd, Matrix.smul_apply, Matrix.one_apply,
        smul_ite, smul_zero]
      have hiff : a.addNat m = b.addNat m ↔ a = b := by
        rw [← natAdd_eq_addNat, ← natAdd_eq_addNat]
        exact ⟨@Fin.natAdd_injective m m a b, congrArg _⟩
      simp only [hiff]
private noncomputable def smoothTensorRight (n m : ℕ) :
    Matrix (Fin 2) (Fin 2) (SmoothTorus 2 0) →ₐ[ℂ]
      Matrix (Fin (m + m)) (Fin (m + m)) (SmoothTorus (n + 2) 0) where
  toFun Y :=
    block2x2
      (Matrix.scalar (Fin m) (smoothEmbedRight n 2 (Y 0 0)))
      (Matrix.scalar (Fin m) (smoothEmbedRight n 2 (Y 0 1)))
      (Matrix.scalar (Fin m) (smoothEmbedRight n 2 (Y 1 0)))
      (Matrix.scalar (Fin m) (smoothEmbedRight n 2 (Y 1 1)))
  map_one' := by
    have h00 : Matrix.scalar (Fin m) (smoothEmbedRight n 2
        ((1 : Matrix (Fin 2) (Fin 2) (SmoothTorus 2 0)) 0 0)) = 1 := by simp
    have h01 : Matrix.scalar (Fin m) (smoothEmbedRight n 2
        ((1 : Matrix (Fin 2) (Fin 2) (SmoothTorus 2 0)) 0 1)) = 0 := by simp
    have h10 : Matrix.scalar (Fin m) (smoothEmbedRight n 2
        ((1 : Matrix (Fin 2) (Fin 2) (SmoothTorus 2 0)) 1 0)) = 0 := by simp
    have h11 : Matrix.scalar (Fin m) (smoothEmbedRight n 2
        ((1 : Matrix (Fin 2) (Fin 2) (SmoothTorus 2 0)) 1 1)) = 1 := by simp
    rw [h00, h01, h10, h11, block2x2_one]
  map_mul' X Y := by
    rw [block2x2_mul]
    congr 1 <;>
    · simp only [← map_mul, ← map_add]
      congr 2; rw [Matrix.mul_apply, Fin.sum_univ_two]
  map_zero' := by
    refine Matrix.ext fun i j ↦ ?_
    refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) j)
      (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) j) i <;>
      simp [block2x2_castAdd_castAdd, block2x2_castAdd_natAdd,
        block2x2_natAdd_castAdd, block2x2_natAdd_natAdd]
  map_add' X Y := by
    refine Matrix.ext fun i j ↦ ?_
    refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) j)
      (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) j) i <;>
      simp only [Matrix.add_apply, natAdd_eq_addNat, block2x2_castAdd_castAdd,
        block2x2_castAdd_natAdd, block2x2_natAdd_castAdd, block2x2_natAdd_natAdd,
        map_add, Matrix.scalar_apply, Matrix.diagonal_apply]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have hsc1 : Matrix.scalar (Fin m) (smoothEmbedRight n 2 (c • (1 : SmoothTorus 2 0))) =
        c • (1 : Matrix (Fin m) (Fin m) (SmoothTorus (n + 2) 0)) := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
        map_smul, map_one, smul_ite, smul_zero]
    have h00 : Matrix.scalar (Fin m) (smoothEmbedRight n 2
        ((c • (1 : Matrix (Fin 2) (Fin 2) (SmoothTorus 2 0))) 0 0)) = c • 1 := by
      simpa using hsc1
    have h01 : Matrix.scalar (Fin m) (smoothEmbedRight n 2
        ((c • (1 : Matrix (Fin 2) (Fin 2) (SmoothTorus 2 0))) 0 1)) = 0 := by simp
    have h10 : Matrix.scalar (Fin m) (smoothEmbedRight n 2
        ((c • (1 : Matrix (Fin 2) (Fin 2) (SmoothTorus 2 0))) 1 0)) = 0 := by simp
    have h11 : Matrix.scalar (Fin m) (smoothEmbedRight n 2
        ((c • (1 : Matrix (Fin 2) (Fin 2) (SmoothTorus 2 0))) 1 1)) = c • 1 := by
      simpa using hsc1
    rw [h00, h01, h10, h11]
    refine Matrix.ext fun i j ↦ ?_
    refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) j)
      (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) j) i
    · simp only [block2x2_castAdd_castAdd, Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_zero]
      have hiff : Fin.castAdd m a = Fin.castAdd m b ↔ a = b :=
        ⟨@Fin.castAdd_injective m m a b, congrArg _⟩
      simp only [hiff]
    · have hne : Fin.castAdd m a ≠ b.addNat m := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [block2x2_castAdd_natAdd, hne]
    · have hne : a.addNat m ≠ Fin.castAdd m b := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [block2x2_natAdd_castAdd, hne]
    · simp only [natAdd_eq_addNat, block2x2_natAdd_natAdd, Matrix.smul_apply, Matrix.one_apply,
        smul_ite, smul_zero]
      have hiff : a.addNat m = b.addNat m ↔ a = b := by
        rw [← natAdd_eq_addNat, ← natAdd_eq_addNat]
        exact ⟨@Fin.natAdd_injective m m a b, congrArg _⟩
      simp only [hiff]
private lemma smoothTensorLeft_conjTranspose {n m : ℕ}
    (X : Matrix (Fin m) (Fin m) (SmoothTorus n 0)) :
    (smoothTensorLeft n m X)ᴴ = smoothTensorLeft n m Xᴴ := by
  change (block2x2 _ _ _ _)ᴴ = _
  rw [block2x2_conjTranspose, Matrix.conjTranspose_zero,
    ← Matrix.conjTranspose_map _ (map_star (smoothEmbedLeft n 2))]
  rfl
private lemma smoothTensorRight_conjTranspose {n m : ℕ}
    (Y : Matrix (Fin 2) (Fin 2) (SmoothTorus 2 0)) :
    (smoothTensorRight n m Y)ᴴ = smoothTensorRight n m Yᴴ := by
  change (block2x2 _ _ _ _)ᴴ = _
  rw [block2x2_conjTranspose]
  have hsc : ∀ c : SmoothTorus 2 0,
      (Matrix.scalar (Fin m) (smoothEmbedRight n 2 c))ᴴ =
        Matrix.scalar (Fin m) (smoothEmbedRight n 2 (star c)) := fun c ↦ by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.conjTranspose_apply, Matrix.scalar_apply, Matrix.diagonal_apply, map_star]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
  simp only [hsc]
  rfl
private lemma smoothTensorLeft_comm_right {n m : ℕ}
    (X : Matrix (Fin m) (Fin m) (SmoothTorus n 0))
    (Y : Matrix (Fin 2) (Fin 2) (SmoothTorus 2 0)) :
    smoothTensorLeft n m X * smoothTensorRight n m Y =
      smoothTensorRight n m Y * smoothTensorLeft n m X := by
  change block2x2 _ _ _ _ * block2x2 _ _ _ _ = block2x2 _ _ _ _ * block2x2 _ _ _ _
  rw [block2x2_mul, block2x2_mul]
  have hcomm : ∀ (A : Matrix (Fin m) (Fin m) (SmoothTorus (n + 2) 0)) (c : SmoothTorus (n + 2) 0),
      A * Matrix.scalar (Fin m) c = Matrix.scalar (Fin m) c * A := fun A c ↦ by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact smoothTorus_zero_mul_comm (A i j) c
  simp only [Matrix.mul_zero, add_zero, zero_add, hcomm]
private lemma smoothTensor_externalProd {n m : ℕ}
    {P : Matrix (Fin m) (Fin m) (SmoothTorus n 0)}
    {Y : Matrix (Fin 2) (Fin 2) (SmoothTorus 2 0)}
    (hP : P * P = P) (hY : Y * Y = Y) :
    ((SmoothTorus.smoothTraceAlg (n + 2) 0).matrix (m + m)).chernChar
        (smoothTensorLeft n m P * smoothTensorRight n m Y) =
      extWedge
        (extEmbedLeft (((SmoothTorus.smoothTraceAlg n 0).matrix m).chernChar P))
        (extEmbedRight (((SmoothTorus.smoothTraceAlg 2 0).matrix 2).chernChar Y)) := by
  refine SmoothTraceAlg.chernChar_externalProd
    ((SmoothTorus.smoothTraceAlg n 0).matrix m)
    ((SmoothTorus.smoothTraceAlg 2 0).matrix 2)
    ((SmoothTorus.smoothTraceAlg (n + 2) 0).matrix (m + m))
    (smoothTensorLeft n m) (smoothTensorRight n m)
    smoothTensorLeft_comm_right
    (fun a X ↦ by
      refine Matrix.ext fun i j ↦ ?_
      refine Fin.addCases (fun r ↦ Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) j)
        (fun r ↦ Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) j) i <;>
        simp [smoothTensorLeft, block2x2_castAdd_castAdd,
          block2x2_castAdd_natAdd, block2x2_natAdd_castAdd, block2x2_natAdd_natAdd,
          SmoothTraceAlg.matrix_deriv_apply, SmoothTorus.smoothTraceAlg_deriv,
          smoothEmbedLeft_deriv_castAdd])
    (fun b X ↦ by
      refine Matrix.ext fun i j ↦ ?_
      refine Fin.addCases (fun r ↦ Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) j)
        (fun r ↦ Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) j) i <;>
        simp [smoothTensorLeft, block2x2_castAdd_castAdd,
          block2x2_castAdd_natAdd, block2x2_natAdd_castAdd, block2x2_natAdd_natAdd,
          SmoothTraceAlg.matrix_deriv_apply, SmoothTorus.smoothTraceAlg_deriv,
          smoothEmbedLeft_deriv_natAdd])
    (fun a Y ↦ by
      refine Matrix.ext fun i j ↦ ?_
      refine Fin.addCases (fun r ↦ Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) j)
        (fun r ↦ Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) j) i <;>
      · simp only [smoothTensorRight, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, SmoothTraceAlg.matrix_deriv_apply, SmoothTorus.smoothTraceAlg_deriv,
          natAdd_eq_addNat, block2x2_castAdd_castAdd, block2x2_castAdd_natAdd,
          block2x2_natAdd_castAdd, block2x2_natAdd_natAdd, Matrix.scalar_apply,
          Matrix.diagonal_apply, Matrix.zero_apply]
        split_ifs
        · exact smoothEmbedRight_deriv_castAdd a _
        · simp)
    (fun b Y ↦ by
      refine Matrix.ext fun i j ↦ ?_
      refine Fin.addCases (fun r ↦ Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) j)
        (fun r ↦ Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) j) i <;>
      · simp only [smoothTensorRight, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, SmoothTraceAlg.matrix_deriv_apply, SmoothTorus.smoothTraceAlg_deriv,
          natAdd_eq_addNat, block2x2_castAdd_castAdd, block2x2_castAdd_natAdd,
          block2x2_natAdd_castAdd, block2x2_natAdd_natAdd, Matrix.scalar_apply,
          Matrix.diagonal_apply]
        split_ifs
        · exact smoothEmbedRight_deriv_natAdd b _
        · simp)
    (fun X Y ↦ by
      have hmul : smoothTensorLeft n m X * smoothTensorRight n m Y =
          let L := X.map (smoothEmbedLeft n 2)
          let R := fun i j ↦ Matrix.scalar (Fin m) (smoothEmbedRight n 2 (Y i j))
          block2x2 (L * R 0 0) (L * R 0 1) (L * R 1 0) (L * R 1 1) := by
        change block2x2 _ _ _ _ * block2x2 _ _ _ _ = _; rw [block2x2_mul]; simp
      rw [hmul, SmoothTraceAlg.matrix_tr_apply, SmoothTraceAlg.matrix_tr_apply,
        SmoothTraceAlg.matrix_tr_apply, Fin.sum_univ_add, Fin.sum_univ_two]
      simp only [natAdd_eq_addNat, block2x2_castAdd_castAdd, block2x2_natAdd_natAdd,
        SmoothTorus.smoothTraceAlg_tr, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.map_apply]
      have htr : ∀ (f : SmoothTorus n 0) (g : SmoothTorus 2 0),
          (smoothEmbedLeft n 2 f * smoothEmbedRight n 2 g).coeff 0 = f.coeff 0 * g.coeff 0 :=
        fun f g ↦ smoothEmbedLeft_mul_right_tr f g
      simp_rw [htr, ← Finset.sum_mul, ← mul_add])
    hP hY

/-- **Chern Character of the Bott-Cone Map**:
$\mathrm{ch}(\beta_{\mathrm{cone}}(x)) = -\,\mathrm{extEmbedLeft}(\mathrm{ch}(x)) \wedge
e_{n} \wedge e_{n+1}$. -/
theorem torusChernHom_bottConeMap (n : ℕ) (x : StarProjection.OrderedK0 (TorusModel n 0)) :
    torusChernHom Matrix.isAlternating_zero (bottConeMap n x) =
      - extWedge (extEmbedLeft (n₂ := 2) (torusChernHom Matrix.isAlternating_zero x))
          (Pi.single ({Fin.natAdd n 0, Fin.natAdd n 1} : Finset (Fin (n + 2))) (1 : ℂ)) := by
  let eLast : ExtForm (n + 2) :=
    Pi.single ({Fin.natAdd n 0, Fin.natAdd n 1} : Finset (Fin (n + 2))) (1 : ℂ)
  let f₁ : StarProjection.OrderedK0 (TorusModel n 0) →+ ExtForm (n + 2) :=
    (torusChernHom Matrix.isAlternating_zero).comp (bottConeMap n)
  let f₂ : StarProjection.OrderedK0 (TorusModel n 0) →+ ExtForm (n + 2) :=
    { toFun := fun g ↦
        - extWedge (extEmbedLeft (n₂ := 2) (torusChernHom Matrix.isAlternating_zero g)) eLast
      map_zero' := by simp [extWedge_zero_left]
      map_add' := fun a b ↦ by
        have hadd : extEmbedLeft (n₂ := 2)
            (torusChernHom Matrix.isAlternating_zero a +
              torusChernHom Matrix.isAlternating_zero b) =
            extEmbedLeft (n₂ := 2) (torusChernHom Matrix.isAlternating_zero a) +
              extEmbedLeft (n₂ := 2) (torusChernHom Matrix.isAlternating_zero b) := by
          ext u; simp only [Pi.add_apply, extEmbedLeft_apply]; split_ifs <;> simp
        simp only [map_add, hadd, extWedge_add_left, neg_add] }
  change f₁ x = f₂ x
  refine DFunLike.congr_fun (StarProjection.OrderedK0.hom_ext fun z ↦
    StarProjection.ProjectionMonoid.ind (fun P_c ↦ ?_) z) x
  obtain ⟨P, hP, hst⟩ := exists_smoothLift_stablyEquiv Matrix.isAlternating_zero P_c
  let m := P_c.size
  let P₀ : Matrix (Fin m) (Fin m) (TorusModel n 0) :=
    P.map (smoothToTorusModel Matrix.isAlternating_zero)
  have hP₀ : IsStarProjection P₀ :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix
      (smoothToTorusModel Matrix.isAlternating_zero) hP
  have hk0 : StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk P_c) =
      StarProjection.k0OfProj P₀ hP₀ := by
    rw [StarProjection.k0OfProj_def]
    exact congrArg StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr hst)
  rw [hk0]
  dsimp only [f₁, f₂, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [torusChernHom_smoothProj Matrix.isAlternating_zero P hP]
  let U' : unitary (CStarMatrix (Fin m) (Fin m) (TorusModel (n + 1) 0)) :=
    mapMatrixUnitary m (torusZeroSuccEquiv n).symm.toStarAlgHom (bottUnitary P₀ hP₀)
  have hbc : bottConeMap n (StarProjection.k0OfProj P₀ hP₀) =
      StarProjection.k0OfProj
        ((bottConeProj U').map (torusZeroSuccEquiv (n + 1)).symm.toStarAlgHom)
        (StarProjection.MatrixProjection.isStarProjection_map_matrix _
          (bottConeProj_isStarProjection U')) -
      StarProjection.k0OfProj (stdScalarProj (TorusModel (n + 2) 0) (m + m) m)
        (isStarProjection_stdScalarProj _ _ _) := by
    simp only [bottConeMap, AddMonoidHom.comp_apply, unitalBottLoop_k0OfProj,
      K1Group.map_k1OfUnitary, unitalConeIndexHom_k1OfUnitary, map_sub,
      StarProjection.OrderedK0.map_k0OfProj]
    congr 1
    exact k0OfProj_eq_of_eq _ (isStarProjection_stdScalarProj _ _ _)
      (map_stdScalarProj (torusZeroSuccEquiv (n + 1)).symm.toStarAlgHom (m + m) m)
  rw [hbc, map_sub]
  let E₀ : Matrix (Fin 2) (Fin 2) (SmoothTorus 2 0) := ![![1, 0], ![0, 0]]
  have hE₀ : IsStarProjection E₀ := by
    refine ⟨?_, ?_⟩
    · refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [E₀]
    · refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      fin_cases i <;> fin_cases j <;> simp [E₀]
  let Q₁ := smoothTensorLeft n m (1 - P) * smoothTensorRight n m E₀
  let Q₂ := smoothTensorLeft n m P * smoothTensorRight n m bottSmoothProj
  let Q := Q₁ + Q₂
  have h1mP : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hP.1.eq]; abel
  have h1mP_sa : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, ← Matrix.star_eq_conjTranspose,
      hP.2.star_eq]
  have hQ₁_id : Q₁ * Q₁ = Q₁ := by
    dsimp only [Q₁]
    calc (smoothTensorLeft n m (1 - P) * smoothTensorRight n m E₀) *
          (smoothTensorLeft n m (1 - P) * smoothTensorRight n m E₀)
        = (smoothTensorLeft n m (1 - P) * smoothTensorLeft n m (1 - P)) *
          (smoothTensorRight n m E₀ * smoothTensorRight n m E₀) := by
            rw [mul_assoc, ← mul_assoc (smoothTensorRight n m E₀),
              ← smoothTensorLeft_comm_right, mul_assoc, mul_assoc]
      _ = Q₁ := by rw [← map_mul, ← map_mul, h1mP, hE₀.1.eq]
  have hQ₂_id : Q₂ * Q₂ = Q₂ := by
    dsimp only [Q₂]
    calc (smoothTensorLeft n m P * smoothTensorRight n m bottSmoothProj) *
          (smoothTensorLeft n m P * smoothTensorRight n m bottSmoothProj)
        = (smoothTensorLeft n m P * smoothTensorLeft n m P) *
          (smoothTensorRight n m bottSmoothProj * smoothTensorRight n m bottSmoothProj) := by
            rw [mul_assoc, ← mul_assoc (smoothTensorRight n m bottSmoothProj),
              ← smoothTensorLeft_comm_right, mul_assoc, mul_assoc]
      _ = Q₂ := by rw [← map_mul, ← map_mul, hP.1.eq, bottSmoothProj_isStarProjection.1.eq]
  have hQ₁Q₂ : Q₁ * Q₂ = 0 := by
    dsimp only [Q₁, Q₂]
    calc (smoothTensorLeft n m (1 - P) * smoothTensorRight n m E₀) *
          (smoothTensorLeft n m P * smoothTensorRight n m bottSmoothProj)
        = (smoothTensorLeft n m (1 - P) * smoothTensorLeft n m P) *
          (smoothTensorRight n m E₀ * smoothTensorRight n m bottSmoothProj) := by
            rw [mul_assoc, ← mul_assoc (smoothTensorRight n m E₀),
              ← smoothTensorLeft_comm_right, mul_assoc, mul_assoc]
      _ = 0 := by rw [← map_mul, sub_mul, one_mul, hP.1.eq, sub_self, map_zero, zero_mul]
  have hQ₂Q₁ : Q₂ * Q₁ = 0 := by
    dsimp only [Q₁, Q₂]
    calc (smoothTensorLeft n m P * smoothTensorRight n m bottSmoothProj) *
          (smoothTensorLeft n m (1 - P) * smoothTensorRight n m E₀)
        = (smoothTensorLeft n m P * smoothTensorLeft n m (1 - P)) *
          (smoothTensorRight n m bottSmoothProj * smoothTensorRight n m E₀) := by
            rw [mul_assoc, ← mul_assoc (smoothTensorRight n m bottSmoothProj),
              ← smoothTensorLeft_comm_right, mul_assoc, mul_assoc]
      _ = 0 := by rw [← map_mul, mul_sub, mul_one, hP.1.eq, sub_self, map_zero, zero_mul]
  have hQ : IsStarProjection Q := by
    refine ⟨?_, ?_⟩
    · change (Q₁ + Q₂) * (Q₁ + Q₂) = Q₁ + Q₂
      rw [add_mul, mul_add, mul_add, hQ₁_id, hQ₂_id, hQ₁Q₂, hQ₂Q₁, add_zero, zero_add]
    · change (Q₁ + Q₂)ᴴ = Q₁ + Q₂
      rw [Matrix.conjTranspose_add]
      congr 1
      · dsimp only [Q₁]
        rw [Matrix.conjTranspose_mul, smoothTensorRight_conjTranspose,
          smoothTensorLeft_conjTranspose, h1mP_sa, ← Matrix.star_eq_conjTranspose, hE₀.2.star_eq,
          smoothTensorLeft_comm_right]
      · dsimp only [Q₂]
        rw [Matrix.conjTranspose_mul, smoothTensorRight_conjTranspose,
          smoothTensorLeft_conjTranspose, ← Matrix.star_eq_conjTranspose,
          bottSmoothProj_isStarProjection.2.star_eq, ← Matrix.star_eq_conjTranspose, hP.2.star_eq,
          smoothTensorLeft_comm_right]
  have hQ_eq : (bottConeProj U').map (torusZeroSuccEquiv (n + 1)).symm.toStarAlgHom =
      Q.map (smoothToTorusModel Matrix.isAlternating_zero) := by
    refine Matrix.ext fun i j ↦ torusEvalPair_injective fun t₁ t₂ ↦ ?_
    let ev := torusEvalPair n t₁ t₂
    have hL_eval : ∀ f : SmoothTorus n 0,
        ev (smoothToTorusModel Matrix.isAlternating_zero (smoothEmbedLeft n 2 f)) =
          smoothToTorusModel Matrix.isAlternating_zero f := fun f ↦ by
      rw [← torusEmbedLeft_smoothToTorusModel]
      exact DFunLike.congr_fun (torusEvalPair_embedLeft n t₁ t₂) _
    have hR_eval : ∀ g : SmoothTorus 2 0,
        ev (smoothToTorusModel Matrix.isAlternating_zero (smoothEmbedRight n 2 g)) =
          (torusEvalPair0 t₁ t₂ (smoothToTorusModel Matrix.isAlternating_zero g)) •
            (1 : TorusModel n 0) := fun g ↦ by
      rw [← torusEmbedRight_smoothToTorusModel]
      exact DFunLike.congr_fun (torusEvalPair_embedRight n t₁ t₂) _
    let z := circlePhase (t₁ : ℝ)
    let zb := star (circlePhase (t₁ : ℝ))
    let U₀ : Matrix (Fin m) (Fin m) (TorusModel n 0) := (1 - P₀) + z • P₀
    have hP₀_sa : P₀ᴴ = P₀ := by rw [← Matrix.star_eq_conjTranspose, hP₀.2.star_eq]
    have hU₀h : U₀ᴴ = (1 - P₀) + zb • P₀ := by
      dsimp only [U₀, zb]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, hP₀_sa]
    have hLHS : ev (((bottConeProj U').map (torusZeroSuccEquiv (n + 1)).symm.toStarAlgHom) i j) =
        bottConeProjMat U₀ U₀ᴴ (t₂ : ℝ) i j := by
      rw [Matrix.map_apply]
      let φ₁ : TorusModel (n + 1) 0 →⋆ₐ[ℂ] TorusModel n 0 :=
        (loopEvalAt t₁).comp (torusZeroSuccEquiv n).toStarAlgHom
      have h1 : ev ((torusZeroSuccEquiv (n + 1)).symm.toStarAlgHom (bottConeProj U' i j)) =
          φ₁ ((bottConeProj U' i j).toContinuousMap t₂) := by
        change φ₁ ((torusZeroSuccEquiv (n + 1)
          ((torusZeroSuccEquiv (n + 1)).symm (bottConeProj U' i j))).toContinuousMap t₂) = _
        rw [(torusZeroSuccEquiv (n + 1)).apply_symm_apply]
      rw [h1, bottConeProj_apply]
      have hmap := congrFun (congrFun (bottConeProjMat_map φ₁.toAlgHom
        (CStarMatrix.ofMatrix.symm (U' : CStarMatrix (Fin m) (Fin m) (TorusModel (n + 1) 0)))
        (CStarMatrix.ofMatrix.symm (U' : CStarMatrix (Fin m) (Fin m) (TorusModel (n + 1) 0)))ᴴ
        (t₂ : ℝ)) i) j
      rw [Matrix.map_apply] at hmap
      change φ₁.toAlgHom _ = _
      rw [hmap]
      have hA : (CStarMatrix.ofMatrix.symm
          (U' : CStarMatrix (Fin m) (Fin m) (TorusModel (n + 1) 0))).map φ₁.toAlgHom = U₀ := by
        refine Matrix.ext fun a b ↦ ?_
        change (torusZeroSuccEquiv n ((torusZeroSuccEquiv n).symm
          ((bottUnitary P₀ hP₀ : CStarMatrix (Fin m) (Fin m) (UnitalLoop (TorusModel n 0)))
            a b))).toContinuousMap t₁ = U₀ a b
        rw [(torusZeroSuccEquiv n).apply_symm_apply, bottUnitary_apply]
        dsimp only [U₀, z]; simp [Matrix.one_apply]
      have hAh : (CStarMatrix.ofMatrix.symm
          (U' : CStarMatrix (Fin m) (Fin m) (TorusModel (n + 1) 0)))ᴴ.map φ₁.toAlgHom = U₀ᴴ := by
        rw [← hA]; exact Matrix.ext fun a b ↦ map_star φ₁ _
      rw [hA, hAh]
    have hQ_eval : (Q.map (ev.comp (smoothToTorusModel Matrix.isAlternating_zero))) i j =
        bottConeProjMat U₀ U₀ᴴ (t₂ : ℝ) i j := by
      have hX_map : ∀ (X : Matrix (Fin m) (Fin m) (SmoothTorus n 0))
          (Y : Matrix (Fin 2) (Fin 2) (SmoothTorus 2 0)),
          (smoothTensorLeft n m X * smoothTensorRight n m Y).map
              (ev.comp (smoothToTorusModel Matrix.isAlternating_zero)) =
            block2x2
              ((torusEvalPair0 t₁ t₂ (smoothToTorusModel Matrix.isAlternating_zero (Y 0 0))) •
                X.map (smoothToTorusModel Matrix.isAlternating_zero))
              ((torusEvalPair0 t₁ t₂ (smoothToTorusModel Matrix.isAlternating_zero (Y 0 1))) •
                X.map (smoothToTorusModel Matrix.isAlternating_zero))
              ((torusEvalPair0 t₁ t₂ (smoothToTorusModel Matrix.isAlternating_zero (Y 1 0))) •
                X.map (smoothToTorusModel Matrix.isAlternating_zero))
              ((torusEvalPair0 t₁ t₂ (smoothToTorusModel Matrix.isAlternating_zero (Y 1 1))) •
                X.map (smoothToTorusModel Matrix.isAlternating_zero)) := fun X Y ↦ by
        have hmul : smoothTensorLeft n m X * smoothTensorRight n m Y =
            let L := X.map (smoothEmbedLeft n 2)
            let R := fun i j ↦ Matrix.scalar (Fin m) (smoothEmbedRight n 2 (Y i j))
            block2x2 (L * R 0 0) (L * R 0 1) (L * R 1 0) (L * R 1 1) := by
          change block2x2 _ _ _ _ * block2x2 _ _ _ _ = _; rw [block2x2_mul]; simp
        rw [hmul, block2x2_map]
        have hblk : ∀ g : SmoothTorus 2 0,
            (X.map (smoothEmbedLeft n 2) * Matrix.scalar (Fin m) (smoothEmbedRight n 2 g)).map
                (ev.comp (smoothToTorusModel Matrix.isAlternating_zero)) =
              (torusEvalPair0 t₁ t₂ (smoothToTorusModel Matrix.isAlternating_zero g)) •
                X.map (smoothToTorusModel Matrix.isAlternating_zero) := fun g ↦ by
          refine Matrix.ext fun a b ↦ ?_
          simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
            mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            StarAlgHom.comp_apply, map_mul, hL_eval, hR_eval, mul_smul_comm, mul_one,
            Matrix.smul_apply]
        rw [hblk, hblk, hblk, hblk]
      have hQ_map : Q.map (ev.comp (smoothToTorusModel Matrix.isAlternating_zero)) =
          Q₁.map (ev.comp (smoothToTorusModel Matrix.isAlternating_zero)) +
          Q₂.map (ev.comp (smoothToTorusModel Matrix.isAlternating_zero)) := by
        refine Matrix.ext fun a b ↦ by simp [Q, map_add]
      have h1mP_map : (1 - P).map (smoothToTorusModel Matrix.isAlternating_zero) = 1 - P₀ := by
        refine Matrix.ext fun a b ↦ ?_
        simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, map_sub, P₀]
        split_ifs <;> simp
      have hb := torusEvalPair0_bottSmoothProj t₁ t₂
      have hb00 := congrFun (congrFun hb 0) 0
      have hb01 := congrFun (congrFun hb 0) 1
      have hb10 := congrFun (congrFun hb 1) 0
      have hb11 := congrFun (congrFun hb 1) 1
      simp only [Matrix.map_apply, StarAlgHom.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hb00 hb01 hb10 hb11
      have hQ1m := hX_map (1 - P) E₀
      have hQ2m := hX_map P bottSmoothProj
      rw [h1mP_map] at hQ1m
      have he00 : torusEvalPair0 t₁ t₂ (smoothToTorusModel Matrix.isAlternating_zero (E₀ 0 0)) =
          1 := by simp [E₀]
      have he01 : torusEvalPair0 t₁ t₂ (smoothToTorusModel Matrix.isAlternating_zero (E₀ 0 1)) =
          0 := by simp [E₀]
      have he10 : torusEvalPair0 t₁ t₂ (smoothToTorusModel Matrix.isAlternating_zero (E₀ 1 0)) =
          0 := by simp [E₀]
      have he11 : torusEvalPair0 t₁ t₂ (smoothToTorusModel Matrix.isAlternating_zero (E₀ 1 1)) =
          0 := by simp [E₀]
      rw [he00, he01, he10, he11, one_smul, zero_smul] at hQ1m
      rw [hb00, hb01, hb10, hb11] at hQ2m
      have hU_add : U₀ + U₀ᴴ - (2 : ℂ) • (1 : Matrix (Fin m) (Fin m) (TorusModel n 0)) =
          (z + zb - 2) • P₀ := by
        rw [hU₀h]; dsimp only [U₀]; module
      have hU_sub1 : (1 : Matrix (Fin m) (Fin m) (TorusModel n 0)) - U₀ = (1 - z) • P₀ := by
        dsimp only [U₀]; module
      have hU_sub2 : U₀ᴴ - 1 = (zb - 1) • P₀ := by rw [hU₀h]; module
      have hU_sub3 : (1 : Matrix (Fin m) (Fin m) (TorusModel n 0)) - U₀ᴴ = (1 - zb) • P₀ := by
        rw [hU₀h]; module
      have hU_sub4 : U₀ - 1 = (z - 1) • P₀ := by dsimp only [U₀]; module
      have hU_sub5 : (2 : ℂ) • (1 : Matrix (Fin m) (Fin m) (TorusModel n 0)) - U₀ - U₀ᴴ =
          (2 - z - zb) • P₀ := by rw [hU₀h]; dsimp only [U₀]; module
      rw [hQ_map, hQ1m, hQ2m, bottConeProjMat_eq]
      refine congrFun (congrFun (Matrix.ext fun r c ↦ ?_) i) j
      refine Fin.addCases (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) c)
        (fun a ↦ Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) c) r
      · simp only [Matrix.add_apply, block2x2_castAdd_castAdd, hU_add]
        have hblock : (1 - P₀) + (1 + (bottF1 (t₂ : ℝ) : ℂ) * (z + zb - 2)) • P₀ =
            1 + (bottF1 (t₂ : ℝ) : ℂ) • ((z + zb - 2) • P₀) := by module
        exact congrFun (congrFun hblock a) b
      · simp only [Matrix.add_apply, natAdd_eq_addNat, block2x2_castAdd_natAdd, Matrix.zero_apply,
          zero_add, hU_sub1, hU_sub2]
        have hblock : ((bottF2 (t₂ : ℝ) : ℂ) * (1 - z) + (bottF3 (t₂ : ℝ) : ℂ) * (zb - 1)) • P₀ =
            (bottF2 (t₂ : ℝ) : ℂ) • ((1 - z) • P₀) + (bottF3 (t₂ : ℝ) : ℂ) • ((zb - 1) • P₀) := by
          module
        exact congrFun (congrFun hblock a) b
      · simp only [Matrix.add_apply, natAdd_eq_addNat, block2x2_natAdd_castAdd, Matrix.zero_apply,
          zero_add, hU_sub3, hU_sub4]
        have hblock : ((bottF2 (t₂ : ℝ) : ℂ) * (1 - zb) + (bottF3 (t₂ : ℝ) : ℂ) * (z - 1)) • P₀ =
            (bottF2 (t₂ : ℝ) : ℂ) • ((1 - zb) • P₀) + (bottF3 (t₂ : ℝ) : ℂ) • ((z - 1) • P₀) := by
          module
        exact congrFun (congrFun hblock a) b
      · simp only [Matrix.add_apply, natAdd_eq_addNat, block2x2_natAdd_natAdd, Matrix.zero_apply,
          zero_add, hU_sub5]
        have hblock : ((bottF1 (t₂ : ℝ) : ℂ) * (2 - z - zb)) • P₀ =
            (bottF1 (t₂ : ℝ) : ℂ) • ((2 - z - zb) • P₀) := by module
        exact congrFun (congrFun hblock a) b
    rw [hLHS, ← hQ_eval]
    rfl
  let S₀ : Matrix (Fin (m + m)) (Fin (m + m)) (SmoothTorus (n + 2) 0) :=
    smoothTensorLeft n m 1 * smoothTensorRight n m E₀
  have hS₀_eq_std : S₀ = stdScalarProj (SmoothTorus (n + 2) 0) (m + m) m := by
    dsimp only [S₀]
    rw [map_one, one_mul, ← block2x2_stdScalarProj]
    change block2x2 (Matrix.scalar (Fin m) (smoothEmbedRight n 2 (E₀ 0 0)))
        (Matrix.scalar (Fin m) (smoothEmbedRight n 2 (E₀ 0 1)))
        (Matrix.scalar (Fin m) (smoothEmbedRight n 2 (E₀ 1 0)))
        (Matrix.scalar (Fin m) (smoothEmbedRight n 2 (E₀ 1 1))) = _
    simp [E₀]
  have hS₀ : IsStarProjection S₀ := by
    rw [hS₀_eq_std]; exact isStarProjection_stdScalarProj _ _ _
  have hS₀_map : stdScalarProj (TorusModel (n + 2) 0) (m + m) m =
      S₀.map (smoothToTorusModel Matrix.isAlternating_zero) := by
    rw [hS₀_eq_std]
    exact (map_stdScalarProj (smoothToTorusModel Matrix.isAlternating_zero) (m + m) m).symm
  rw [k0OfProj_eq_of_eq _
        (StarProjection.MatrixProjection.isStarProjection_map_matrix
          (smoothToTorusModel Matrix.isAlternating_zero) hQ) hQ_eq,
      k0OfProj_eq_of_eq _
        (StarProjection.MatrixProjection.isStarProjection_map_matrix
          (smoothToTorusModel Matrix.isAlternating_zero) hS₀) hS₀_map,
      torusChernHom_smoothProj Matrix.isAlternating_zero Q hQ,
      torusChernHom_smoothProj Matrix.isAlternating_zero S₀ hS₀]
  have hchE₀ : ((SmoothTorus.smoothTraceAlg 2 0).matrix 2).chernChar E₀ = Pi.single ∅ 1 := by
    ext s
    by_cases hs : s = ∅
    · subst hs
      rw [SmoothTraceAlg.chernChar_empty, SmoothTraceAlg.matrix_tr_apply, Fin.sum_univ_two]
      simp [E₀]
    · rw [Pi.single_eq_of_ne hs, SmoothTraceAlg.chernChar_def, Finset.sum_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      cases r with
      | zero =>
        exact ((SmoothTorus.smoothTraceAlg 2 0).matrix 2).chernDeg_eq_zero_of_ne_card 0 E₀
          (by simp [Finset.card_eq_zero.not.mpr hs])
      | succ r =>
        have hd0 : ((SmoothTorus.smoothTraceAlg 2 0).matrix 2).formDiff (formOf0 E₀) = 0 := by
          funext u; rw [SmoothTraceAlg.formDiff_of0]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          split_ifs
          · refine Matrix.ext fun i j ↦ ?_
            rw [SmoothTraceAlg.matrix_deriv_apply, SmoothTorus.smoothTraceAlg_deriv]
            fin_cases i <;> fin_cases j
            · ext k
              by_cases hk : k = 0
              · subst hk; simp [E₀, SmoothTorus.one_coeff]
              · simp [E₀, SmoothTorus.one_coeff, hk]
            · simp [E₀]
            · simp [E₀]
            · simp [E₀]
          · rfl
        have hpow0 : formPow (((SmoothTorus.smoothTraceAlg 2 0).matrix 2).formDiff (formOf0 E₀))
            (2 * (r + 1)) = 0 := by
          rw [hd0, Nat.mul_succ, formPow_succ, formMul_zero_right]
        rw [SmoothTraceAlg.chernDeg_def, hpow0, formMul_zero_right]; simp
  have hchQ : ((SmoothTorus.smoothTraceAlg (n + 2) 0).matrix (m + m)).chernChar Q =
      extWedge (extEmbedLeft (((SmoothTorus.smoothTraceAlg n 0).matrix m).chernChar (1 - P)))
        (extEmbedRight (Pi.single ∅ 1)) +
      extWedge (extEmbedLeft (((SmoothTorus.smoothTraceAlg n 0).matrix m).chernChar P))
        (extEmbedRight (Pi.single ∅ 1 - Pi.single ({0, 1} : Finset (Fin 2)) 1)) := by
    rw [chernChar_add_of_orthog _ hQ₁_id hQ₂_id hQ₁Q₂ hQ₂Q₁,
      smoothTensor_externalProd h1mP hE₀.1.eq,
      smoothTensor_externalProd hP.1.eq bottSmoothProj_isStarProjection.1.eq,
      hchE₀, chernChar_bottSmoothProj]
  have hchS₀ : ((SmoothTorus.smoothTraceAlg (n + 2) 0).matrix (m + m)).chernChar S₀ =
      extWedge (extEmbedLeft (((SmoothTorus.smoothTraceAlg n 0).matrix m).chernChar (1 - P)))
        (extEmbedRight (Pi.single ∅ 1)) +
      extWedge (extEmbedLeft (((SmoothTorus.smoothTraceAlg n 0).matrix m).chernChar P))
        (extEmbedRight (Pi.single ∅ 1)) := by
    have h1_split : (1 : Matrix (Fin m) (Fin m) (SmoothTorus n 0)) = (1 - P) + P := by abel
    have hch1 : ((SmoothTorus.smoothTraceAlg n 0).matrix m).chernChar 1 =
        ((SmoothTorus.smoothTraceAlg n 0).matrix m).chernChar (1 - P) +
        ((SmoothTorus.smoothTraceAlg n 0).matrix m).chernChar P := by
      conv_lhs => rw [h1_split]
      exact chernChar_add_of_orthog _ h1mP hP.1.eq
        (by rw [sub_mul, one_mul, hP.1.eq, sub_self])
        (by rw [mul_sub, mul_one, hP.1.eq, sub_self])
    have haddL : extEmbedLeft (n₂ := 2)
        (((SmoothTorus.smoothTraceAlg n 0).matrix m).chernChar (1 - P) +
          ((SmoothTorus.smoothTraceAlg n 0).matrix m).chernChar P) =
        extEmbedLeft (((SmoothTorus.smoothTraceAlg n 0).matrix m).chernChar (1 - P)) +
        extEmbedLeft (((SmoothTorus.smoothTraceAlg n 0).matrix m).chernChar P) := by
      ext u; simp only [Pi.add_apply, extEmbedLeft_apply]; split_ifs <;> simp
    rw [smoothTensor_externalProd (mul_one 1) hE₀.1.eq, hchE₀, hch1, haddL, extWedge_add_left]
  have hsubR : extEmbedRight (n₁ := n)
      (Pi.single (∅ : Finset (Fin 2)) (1 : ℂ) - Pi.single ({0, 1} : Finset (Fin 2)) 1) =
      extEmbedRight (Pi.single (∅ : Finset (Fin 2)) (1 : ℂ)) - eLast := by
    have hset : ({0, 1} : Finset (Fin 2)).map (natAddEmb n 2) =
        {Fin.natAdd n 0, Fin.natAdd n 1} := by
      have hval : ∀ i : Fin 2, natAddEmb n 2 i = Fin.natAdd n i := fun _ ↦ rfl
      ext x; simp [hval]
    have heLast :
        eLast = extEmbedRight (n₁ := n) (Pi.single ({0, 1} : Finset (Fin 2)) (1 : ℂ)) := by
      dsimp only [eLast]; rw [← hset, extEmbedRight_single]
    rw [heLast]; ext u; simp only [Pi.sub_apply, extEmbedRight_apply]; split_ifs <;> simp
  rw [hchQ, hchS₀, hsubR]
  let ωP := extEmbedLeft (n₂ := 2) (((SmoothTorus.smoothTraceAlg n 0).matrix m).chernChar P)
  have hneg : extWedge ωP (-eLast) = - extWedge ωP eLast := by
    simpa using extWedge_smul_right (-1 : ℂ) ωP eLast
  rw [sub_eq_add_neg (extEmbedRight (Pi.single (∅ : Finset (Fin 2)) (1 : ℂ))) eLast,
    extWedge_add_right, hneg]
  abel

/-- An exterior form $\omega \in \Lambda^\bullet(\mathbb{C}^n)$ is an integral even form if it
vanishes on odd-cardinality subsets and takes integer values on even-cardinality subsets. -/
def IsIntegralEvenForm {n : ℕ} (ω : ExtForm n) : Prop :=
  (∀ u : Finset (Fin n), Odd u.card → ω u = 0) ∧
    (∀ u : Finset (Fin n), Even u.card → ∃ z : ℤ, ω u = (z : ℂ))

/-- The zero exterior form is an integral even form. -/
@[simp] lemma isIntegralEvenForm_zero (n : ℕ) : IsIntegralEvenForm (0 : ExtForm n) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ ⟨0, by simp⟩⟩

/-- The unit $0$-form `Pi.single ∅ 1` is a nonzero integral even form. -/
lemma isIntegralEvenForm_single_empty (n : ℕ) :
    IsIntegralEvenForm (Pi.single (∅ : Finset (Fin n)) (1 : ℂ)) :=
  ⟨fun u hu ↦ by simp [Pi.single_eq_of_ne (fun (h : u = ∅) ↦ by subst h; simp at hu)],
    fun u _ ↦ if hu : u = ∅ then ⟨1, by simp [hu]⟩ else ⟨0, by simp [Pi.single_eq_of_ne hu]⟩⟩

/-- The half-integer $0$-form `Pi.single ∅ (1 / 2)` is not an integral even form. -/
lemma not_isIntegralEvenForm_half_single_empty (n : ℕ) :
    ¬ IsIntegralEvenForm (Pi.single (∅ : Finset (Fin n)) ((1 : ℂ) / 2)) := fun h ↦ by
  obtain ⟨z, hz⟩ := h.2 ∅ (by simp)
  have hre : (1 : ℝ) / 2 = (z : ℝ) := by simpa using congrArg Complex.re hz
  have h2 : (1 : ℤ) = 2 * z := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (z : ℝ))
  omega

/-- The unit $1$-form `Pi.single {0} 1` on `Fin (n + 1)` is not an integral even form. -/
lemma not_isIntegralEvenForm_single_zero (n : ℕ) :
    ¬ IsIntegralEvenForm (Pi.single ({0} : Finset (Fin (n + 1))) (1 : ℂ)) := fun h ↦ by
  have h0 := h.1 {0} (by simp)
  simp at h0
private lemma isIntegralEvenForm_add {n : ℕ} {ω₁ ω₂ : ExtForm n}
    (h₁ : IsIntegralEvenForm ω₁) (h₂ : IsIntegralEvenForm ω₂) :
    IsIntegralEvenForm (ω₁ + ω₂) := by
  refine ⟨fun u hu ↦ by simp [h₁.1 u hu, h₂.1 u hu], fun u hu ↦ ?_⟩
  obtain ⟨z₁, hz₁⟩ := h₁.2 u hu
  obtain ⟨z₂, hz₂⟩ := h₂.2 u hu
  exact ⟨z₁ + z₂, by simp [hz₁, hz₂]⟩
private lemma isIntegralEvenForm_neg {n : ℕ} {ω : ExtForm n} (h : IsIntegralEvenForm ω) :
    IsIntegralEvenForm (-ω) := by
  refine ⟨fun u hu ↦ by simp [h.1 u hu], fun u hu ↦ ?_⟩
  obtain ⟨z, hz⟩ := h.2 u hu
  exact ⟨-z, by simp [hz]⟩
private lemma map_preimage_castAdd {n₁ n₂ : ℕ} {u : Finset (Fin (n₁ + n₂))}
    (hsub : ∀ x ∈ u, x.val < n₁) :
    (u.preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn).map
      (castAddEmb n₁ n₂) = u := by
  have hval : ∀ i : Fin n₁, castAddEmb n₁ n₂ i = Fin.castAdd n₂ i := fun _ ↦ rfl
  ext x; simp only [Finset.mem_map, Finset.mem_preimage, hval]
  exact ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hx ↦ ⟨⟨x.val, hsub x hx⟩, by simpa using hx, Fin.ext rfl⟩⟩
private lemma card_preimage_castAdd {n₁ n₂ : ℕ} {u : Finset (Fin (n₁ + n₂))}
    (hsub : ∀ x ∈ u, x.val < n₁) :
    (u.preimage (Fin.castAdd n₂) (Fin.castAdd_injective n₁ n₂).injOn).card = u.card := by
  rw [← Finset.card_map (castAddEmb n₁ n₂), map_preimage_castAdd hsub]
private lemma card_preimage_erase_lastTwo {m : ℕ} {u : Finset (Fin (m + 2))}
    (hmem : Fin.natAdd m (0 : Fin 2) ∈ u ∧ Fin.natAdd m (1 : Fin 2) ∈ u) :
    (((u.erase (Fin.natAdd m 1)).erase (Fin.natAdd m 0)).preimage
      (Fin.castAdd 2) (Fin.castAdd_injective m 2).injOn).card + 2 = u.card := by
  let v := (u.erase (Fin.natAdd m (1 : Fin 2))).erase (Fin.natAdd m (0 : Fin 2))
  have hv_lt : ∀ a ∈ v, a.val < m := fun a ha ↦ by
    simp only [v, Finset.mem_erase] at ha
    have hv0 : a.val ≠ m := fun h ↦ ha.1 (Fin.ext (by simp [h]))
    have hv1 : a.val ≠ m + 1 := fun h ↦ ha.2.1 (Fin.ext (by simp [h]))
    omega
  have hvc : (v.preimage (Fin.castAdd 2) (Fin.castAdd_injective m 2).injOn).card = v.card :=
    card_preimage_castAdd hv_lt
  have hne01 : Fin.natAdd m (0 : Fin 2) ≠ Fin.natAdd m (1 : Fin 2) := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  have h0_in : Fin.natAdd m (0 : Fin 2) ∈ u.erase (Fin.natAdd m (1 : Fin 2)) :=
    Finset.mem_erase.mpr ⟨hne01, hmem.1⟩
  have h1 := Finset.card_erase_add_one hmem.2
  have h2 : v.card + 1 = (u.erase (Fin.natAdd m (1 : Fin 2))).card :=
    Finset.card_erase_add_one h0_in
  change (v.preimage (Fin.castAdd 2) (Fin.castAdd_injective m 2).injOn).card + 2 = u.card
  omega
private lemma isIntegralEvenForm_extEmbedLeft {n₁ n₂ : ℕ} {ω : ExtForm n₁}
    (h : IsIntegralEvenForm ω) : IsIntegralEvenForm (extEmbedLeft (n₂ := n₂) ω) := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [extEmbedLeft_apply]; split_ifs with hsub
    · exact h.1 _ ((card_preimage_castAdd hsub).symm ▸ hu)
    · rfl
  · rw [extEmbedLeft_apply]; split_ifs with hsub
    · exact h.2 _ ((card_preimage_castAdd hsub).symm ▸ hu)
    · exact ⟨0, by simp⟩
private lemma extWedge_extEmbedLeft_lastTwo {n : ℕ} (ω : ExtForm n) (u : Finset (Fin (n + 2))) :
    extWedge (extEmbedLeft (n₂ := 2) ω)
        (Pi.single ({Fin.natAdd n 0, Fin.natAdd n 1} : Finset (Fin (n + 2))) (1 : ℂ)) u =
      if Fin.natAdd n 0 ∈ u ∧ Fin.natAdd n 1 ∈ u then
        ω ((u.erase (Fin.natAdd n 1)).erase (Fin.natAdd n 0)
          |>.preimage (Fin.castAdd 2) (Fin.castAdd_injective n 2).injOn)
      else 0 := by
  let e2 : Finset (Fin (n + 2)) := {Fin.natAdd n 0, Fin.natAdd n 1}
  rw [extWedge_apply]
  by_cases hmem : Fin.natAdd n 0 ∈ u ∧ Fin.natAdd n 1 ∈ u
  · have hsub2 : e2 ⊆ u := fun x hx ↦ by
      simp only [e2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact hmem.1; exact hmem.2]
    have hdiff_mem : u \ e2 ∈ u.powerset := Finset.mem_powerset.mpr Finset.sdiff_subset
    rw [Finset.sum_eq_single (u \ e2)]
    · have hu_sdiff : u \ (u \ e2) = e2 := Finset.sdiff_sdiff_eq_self hsub2
      have hlt : ∀ x ∈ u \ e2, x.val < n := fun x hx ↦ by
        rw [Finset.mem_sdiff] at hx
        have hx0 : x ≠ Fin.natAdd n 0 := fun h ↦ hx.2 (by simp [e2, h])
        have hx1 : x ≠ Fin.natAdd n 1 := fun h ↦ hx.2 (by simp [e2, h])
        have hlt2 := x.isLt
        have hv0 : x.val ≠ n := fun h ↦ hx0 (Fin.ext (by simp [h]))
        have hv1 : x.val ≠ n + 1 := fun h ↦ hx1 (Fin.ext (by simp [h]))
        omega
      have hsign : extSign (u \ e2) e2 = 1 := by
        rw [extSign_def]
        have hempty : ((u \ e2) ×ˢ e2).filter (fun p ↦ p.2 < p.1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro ⟨x, y⟩ hxy
          rw [Finset.mem_product] at hxy
          have hyge : n ≤ y.val := by
            have hy := hxy.2
            simp only [e2, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> simp
          exact not_lt.mpr (Nat.le_of_lt (Nat.lt_of_lt_of_le (hlt x hxy.1) hyge))
        rw [hempty, Finset.card_empty, pow_zero]
      have hpre_eq : u \ e2 = (u.erase (Fin.natAdd n 1)).erase (Fin.natAdd n 0) := by
        ext x; simp [e2]; tauto
      rw [hu_sdiff, Pi.single_eq_same, hsign, one_mul, mul_one, extEmbedLeft_apply, hpre_eq]
      simp only [hpre_eq] at hlt
      split_ifs; rfl
    · intro s hs hne
      have hsd : u \ s ≠ {Fin.natAdd n (0 : Fin 2), Fin.natAdd n (1 : Fin 2)} := fun h ↦ by
        change u \ s = e2 at h
        exact hne (by rw [← h, Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hs)])
      rw [Pi.single_eq_of_ne hsd, mul_zero]
    · intro hnot; exact absurd hdiff_mem hnot
  · simp only [hmem, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hsd : u \ s ≠ {Fin.natAdd n (0 : Fin 2), Fin.natAdd n (1 : Fin 2)} := fun h ↦ by
      change u \ s = e2 at h
      have hsub2 : e2 ⊆ u := by rw [← h]; exact Finset.sdiff_subset
      exact hmem ⟨hsub2 (by simp [e2]), hsub2 (by simp [e2])⟩
    rw [Pi.single_eq_of_ne hsd, mul_zero]
private lemma torusZeroSuccEquiv_symm_comp_const (k : ℕ) :
    (torusZeroSuccEquiv k).symm.toStarAlgHom.comp (UnitalLoop.const (TorusModel k 0)) =
      torusZeroStepIncl k :=
  StarAlgHom.ext fun a ↦ by
    apply (torusZeroSuccEquiv k).injective
    change torusZeroSuccEquiv k ((torusZeroSuccEquiv k).symm (UnitalLoop.const _ a)) =
      torusZeroSuccEquiv k (torusZeroStepIncl k a)
    rw [(torusZeroSuccEquiv k).apply_symm_apply, torusZeroSuccEquiv_zeroStepIncl]
private def starAlgToNSR {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (φ : A →⋆ₐ[ℂ] B) :
    A →⋆ₙ+* B where
  toFun := φ; map_zero' := map_zero φ; map_add' := map_add φ
  map_mul' := map_mul φ; map_star' := map_star φ
private lemma k0Map_comp_starAlgHom {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [CStarAlgebra C] (ψ : B →⋆ₐ[ℂ] C) (φ : A →⋆ₐ[ℂ] B) (x : StarProjection.OrderedK0 A) :
    StarProjection.OrderedK0.map ψ (StarProjection.OrderedK0.map φ x) =
      StarProjection.OrderedK0.map (ψ.comp φ) x := by
  have h1 := StarProjection.OrderedK0.map_congr (φ := φ) (ψ := starAlgToNSR φ) fun _ ↦ rfl
  have h2 := StarProjection.OrderedK0.map_congr (φ := ψ) (ψ := starAlgToNSR ψ) fun _ ↦ rfl
  have h3 := StarProjection.OrderedK0.map_congr (φ := (starAlgToNSR ψ).comp (starAlgToNSR φ))
    (ψ := ψ.comp φ) fun _ ↦ rfl
  rw [DFunLike.congr_fun h1 x, DFunLike.congr_fun h2, ← AddMonoidHom.comp_apply,
    ← StarProjection.OrderedK0.map_comp, h3]
private lemma k0Map_id_starAlgHom {A : Type*} [CStarAlgebra A] (x : StarProjection.OrderedK0 A) :
    StarProjection.OrderedK0.map (StarAlgHom.id ℂ A) x = x := by
  have h := StarProjection.OrderedK0.map_congr (φ := StarAlgHom.id ℂ A)
    (ψ := NonUnitalStarRingHom.id A) fun _ ↦ rfl
  rw [h, StarProjection.OrderedK0.map_id]; rfl
private lemma isIntegralEvenForm_torusChernHom :
    ∀ (n : ℕ) (x : StarProjection.OrderedK0 (TorusModel n 0)),
      IsIntegralEvenForm (torusChernHom Matrix.isAlternating_zero x)
  | 0, x => by
    let eC : StarProjection.OrderedK0 (TorusModel 0 0) ≃+ ℤ :=
      StarProjection.orderedK0EquivIntOfEquivNat StarProjection.projectionMonoidComplexEquivNat
    have he1 : eC (StarProjection.k0Unit (TorusModel 0 0)) = 1 :=
      StarProjection.orderedK0ComplexIsoInt_k0Unit
    have hx : x = (eC x) • StarProjection.k0Unit (TorusModel 0 0) :=
      eC.injective (by rw [map_zsmul, he1, smul_eq_mul, mul_one])
    rw [hx, map_zsmul, torusChernHom_k0Unit]
    refine ⟨fun u hu ↦ by have hu0 : u = ∅ := Subsingleton.elim u ∅; subst hu0; simp at hu,
      fun u _ ↦ ?_⟩
    have hu0 : u = ∅ := Subsingleton.elim u ∅; subst hu0; exact ⟨eC x, by simp⟩
  | 1, x => by
    obtain ⟨x₀, y, hdecomp⟩ := k0_unitalLoop_decomp
      (StarProjection.OrderedK0.map (torusZeroSuccEquiv 0).toStarAlgHom x)
    have hy : y = 0 := @Subsingleton.elim _ K1Group.subsingleton_complex y 0
    rw [hy, map_zero, add_zero] at hdecomp
    have hx : x = StarProjection.OrderedK0.map (torusZeroStepIncl 0) x₀ := by
      have h1 := congrArg (StarProjection.OrderedK0.map (torusZeroSuccEquiv 0).symm.toStarAlgHom)
        hdecomp
      rw [k0Map_comp_starAlgHom, k0Map_comp_starAlgHom, torusZeroSuccEquiv_symm_comp_const 0] at h1
      have hid : (torusZeroSuccEquiv 0).symm.toStarAlgHom.comp
          (torusZeroSuccEquiv 0).toStarAlgHom = StarAlgHom.id ℂ (TorusModel 1 0) :=
        StarAlgHom.ext fun a ↦ (torusZeroSuccEquiv 0).symm_apply_apply a
      rw [hid, k0Map_id_starAlgHom] at h1; exact h1
    rw [hx, torusChernHom_stepIncl 0 x₀]
    exact isIntegralEvenForm_extEmbedLeft (isIntegralEvenForm_torusChernHom 0 x₀)
  | m + 2, x => by
    obtain ⟨x₀, y, hdecomp⟩ := k0_unitalLoop_decomp
      (StarProjection.OrderedK0.map (torusZeroSuccEquiv (m + 1)).toStarAlgHom x)
    have hx : x = StarProjection.OrderedK0.map (torusZeroStepIncl (m + 1)) x₀ +
        StarProjection.OrderedK0.map (torusZeroSuccEquiv (m + 1)).symm.toStarAlgHom
          (unitalConeIndexHom (TorusModel (m + 1) 0) y) := by
      have h1 := congrArg
        (StarProjection.OrderedK0.map (torusZeroSuccEquiv (m + 1)).symm.toStarAlgHom) hdecomp
      rw [map_add, k0Map_comp_starAlgHom, k0Map_comp_starAlgHom,
        torusZeroSuccEquiv_symm_comp_const (m + 1)] at h1
      have hid : (torusZeroSuccEquiv (m + 1)).symm.toStarAlgHom.comp
          (torusZeroSuccEquiv (m + 1)).toStarAlgHom = StarAlgHom.id ℂ (TorusModel (m + 2) 0) :=
        StarAlgHom.ext fun a ↦ (torusZeroSuccEquiv (m + 1)).symm_apply_apply a
      rw [hid, k0Map_id_starAlgHom] at h1; exact h1
    obtain ⟨y₀, z, hy_decomp⟩ := k1_unitalLoop_decomp
      (K1Group.map (torusZeroSuccEquiv m).toStarAlgHom y)
    have hy : y = K1Group.map (torusZeroStepIncl m) y₀ +
        K1Group.map (torusZeroSuccEquiv m).symm.toStarAlgHom
          (unitalBottLoop (TorusModel m 0) z) := by
      have h1 := congrArg (K1Group.map (torusZeroSuccEquiv m).symm.toStarAlgHom) hy_decomp
      rw [map_add, ← AddMonoidHom.comp_apply, ← K1Group.map_comp,
        ← AddMonoidHom.comp_apply, ← K1Group.map_comp,
        torusZeroSuccEquiv_symm_comp_const m] at h1
      have hid : (torusZeroSuccEquiv m).symm.toStarAlgHom.comp
          (torusZeroSuccEquiv m).toStarAlgHom = StarAlgHom.id ℂ (TorusModel (m + 1) 0) :=
        StarAlgHom.ext fun a ↦ (torusZeroSuccEquiv m).symm_apply_apply a
      rw [hid, K1Group.map_id, AddMonoidHom.id_apply] at h1; exact h1
    rw [hx, hy, map_add, map_add, map_add, map_add]
    refine isIntegralEvenForm_add ?_ (isIntegralEvenForm_add ?_ ?_)
    · rw [torusChernHom_stepIncl (m + 1) x₀]
      exact isIntegralEvenForm_extEmbedLeft (isIntegralEvenForm_torusChernHom (m + 1) x₀)
    · let w : StarProjection.OrderedK0 (TorusModel (m + 1) 0) :=
        StarProjection.OrderedK0.map (torusZeroSuccEquiv m).symm.toStarAlgHom
          (unitalConeIndexHom (TorusModel m 0) y₀)
      let σ : Equiv.Perm (Fin (m + 2)) :=
        Equiv.swap (Fin.natAdd m (0 : Fin 2)) (Fin.natAdd m (1 : Fin 2))
      have hterm : StarProjection.OrderedK0.map (torusZeroSuccEquiv (m + 1)).symm.toStarAlgHom
          (unitalConeIndexHom (TorusModel (m + 1) 0) (K1Group.map (torusZeroStepIncl m) y₀)) =
          StarProjection.OrderedK0.map (torusPermEquiv σ).toStarAlgHom
            (StarProjection.OrderedK0.map (torusZeroStepIncl (m + 1)) w) := by
        rw [← unitalConeIndexHom_natural]
        dsimp only [w]
        rw [k0Map_comp_starAlgHom, k0Map_comp_starAlgHom, k0Map_comp_starAlgHom]
        have hcomp : (torusZeroSuccEquiv (m + 1)).symm.toStarAlgHom.comp
            (UnitalLoop.map (torusZeroStepIncl m)) =
            ((torusPermEquiv σ).toStarAlgHom.comp (torusZeroStepIncl (m + 1))).comp
              (torusZeroSuccEquiv m).symm.toStarAlgHom := by
          refine StarAlgHom.ext fun f ↦ ?_
          have h := DFunLike.congr_fun (torusZeroSucc_loopStepIncl_eq_swap m)
            ((torusZeroSuccEquiv m).symm f)
          change (torusZeroSuccEquiv (m + 1)).symm (UnitalLoop.map (torusZeroStepIncl m)
              (torusZeroSuccEquiv m ((torusZeroSuccEquiv m).symm f))) =
            torusPermEquiv σ (torusZeroStepIncl (m + 1) ((torusZeroSuccEquiv m).symm f)) at h
          change (torusZeroSuccEquiv (m + 1)).symm (UnitalLoop.map (torusZeroStepIncl m) f) =
            torusPermEquiv σ (torusZeroStepIncl (m + 1) ((torusZeroSuccEquiv m).symm f))
          rw [← h, (torusZeroSuccEquiv m).apply_symm_apply]
        rw [hcomp]
      rw [hterm]
      have hw : IsIntegralEvenForm (torusChernHom Matrix.isAlternating_zero
          (StarProjection.OrderedK0.map (torusZeroStepIncl (m + 1)) w)) := by
        rw [torusChernHom_stepIncl (m + 1) w]
        exact isIntegralEvenForm_extEmbedLeft (isIntegralEvenForm_torusChernHom (m + 1) w)
      refine ⟨fun u hu ↦ torusChernHom_odd Matrix.isAlternating_zero _ hu, fun u hu ↦ ?_⟩
      rw [torusChernHom_perm]
      have hcard : (u.map σ.symm.toEmbedding).card = u.card := Finset.card_map _
      obtain ⟨k, hk⟩ := hw.2 (u.map σ.symm.toEmbedding) (hcard.symm ▸ hu)
      rw [hk]
      let N := (((u.map σ.symm.toEmbedding) ×ˢ (u.map σ.symm.toEmbedding)).filter
        (fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1)).card
      refine ⟨(-1 : ℤ) ^ N * k, ?_⟩
      change ((-1 : ℂ) ^ N) * (k : ℂ) = (((-1 : ℤ) ^ N * k : ℤ) : ℂ); push_cast; rfl
    · change IsIntegralEvenForm (torusChernHom Matrix.isAlternating_zero (bottConeMap m z))
      rw [torusChernHom_bottConeMap m z]
      refine isIntegralEvenForm_neg ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · rw [extWedge_extEmbedLeft_lastTwo]; split_ifs with hmem
        · have hcard := card_preimage_erase_lastTwo hmem
          have hodd : Odd (((u.erase (Fin.natAdd m 1)).erase (Fin.natAdd m 0)).preimage
              (Fin.castAdd 2) (Fin.castAdd_injective m 2).injOn).card := by
            rcases hu with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
          exact (isIntegralEvenForm_torusChernHom m z).1 _ hodd
        · rfl
      · rw [extWedge_extEmbedLeft_lastTwo]; split_ifs with hmem
        · have hcard := card_preimage_erase_lastTwo hmem
          have heven : Even (((u.erase (Fin.natAdd m 1)).erase (Fin.natAdd m 0)).preimage
              (Fin.castAdd 2) (Fin.castAdd_injective m 2).injOn).card := by
            rcases hu with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
          exact (isIntegralEvenForm_torusChernHom m z).2 _ heven
        · exact ⟨0, by simp⟩
private lemma exists_k0_torusChernHom_single :
    ∀ (n : ℕ) (s : Finset (Fin n)), Even s.card →
      ∃ x : StarProjection.OrderedK0 (TorusModel n 0),
        torusChernHom Matrix.isAlternating_zero x = Pi.single s (1 : ℂ)
  | n, s, hs => by
    by_cases h0 : s = ∅
    · subst h0; exact ⟨StarProjection.k0Unit (TorusModel n 0), torusChernHom_k0Unit _⟩
    · have hge2 : 2 ≤ s.card := by
        rcases hs with ⟨r, hr⟩
        have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        omega
      have hn2 : 2 ≤ n := le_trans hge2 (by simpa using s.card_le_univ)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      obtain ⟨b, hb_er⟩ : (s.erase a).Nonempty := Finset.card_pos.mp (by
        have := Finset.card_erase_add_one ha; omega)
      have hab : b ≠ a := (Finset.mem_erase.mp hb_er).1
      have hb : b ∈ s := (Finset.mem_erase.mp hb_er).2
      let i0 : Fin (m + 2) := Fin.natAdd m 0
      let i1 : Fin (m + 2) := Fin.natAdd m 1
      have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
      let τ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap i0 a
      let b' : Fin (m + 2) := τ₁.symm b
      have hb'0 : b' ≠ i0 := fun h ↦ hab (by
        have := congrArg τ₁ h; simp only [b', Equiv.apply_symm_apply] at this
        rw [this]; exact Equiv.swap_apply_left i0 a)
      let σ : Equiv.Perm (Fin (m + 2)) := τ₁ * Equiv.swap i1 b'
      have hσ0 : σ i0 = a := by
        change τ₁ (Equiv.swap i1 b' i0) = a
        rw [Equiv.swap_apply_of_ne_of_ne hi01 hb'0.symm]; exact Equiv.swap_apply_left i0 a
      have hσ1 : σ i1 = b := by
        change τ₁ (Equiv.swap i1 b' i1) = b
        rw [Equiv.swap_apply_left]; exact Equiv.apply_symm_apply τ₁ b
      let s' : Finset (Fin (m + 2)) := s.map σ.symm.toEmbedding
      have hi0_s' : i0 ∈ s' := Finset.mem_map.mpr ⟨a, ha, by simp [← hσ0]⟩
      have hi1_s' : i1 ∈ s' := Finset.mem_map.mpr ⟨b, hb, by simp [← hσ1]⟩
      let v : Finset (Fin (m + 2)) := (s'.erase i1).erase i0
      let t : Finset (Fin m) := v.preimage (Fin.castAdd 2) (Fin.castAdd_injective m 2).injOn
      have hv_lt : ∀ x ∈ v, x.val < m := fun x hx ↦ by
        simp only [v, Finset.mem_erase] at hx
        have hv0 : x.val ≠ m := fun h ↦ hx.1 (Fin.ext (by simp [i0, h]))
        have hv1 : x.val ≠ m + 1 := fun h ↦ hx.2.1 (Fin.ext (by simp [i1, h]))
        omega
      have ht_map : t.map (castAddEmb m 2) = v := map_preimage_castAdd hv_lt
      have ht_even : Even t.card := by
        have hcard := card_preimage_erase_lastTwo (u := s') ⟨hi0_s', hi1_s'⟩
        have hs'c : s'.card = s.card := Finset.card_map _
        change t.card + 2 = s'.card at hcard; rcases hs with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
      obtain ⟨x_t, hx_t⟩ := exists_k0_torusChernHom_single m t ht_even
      let y := StarProjection.OrderedK0.map (torusPermEquiv σ).toStarAlgHom (- bottConeMap m x_t)
      have hy_val : ∀ u : Finset (Fin (m + 2)),
          torusChernHom Matrix.isAlternating_zero y u =
            if u = s then permFinsetSign σ s' else 0 := fun u ↦ by
        dsimp only [y]
        rw [torusChernHom_perm, map_neg, torusChernHom_bottConeMap, neg_neg, hx_t,
          extWedge_extEmbedLeft_lastTwo]
        by_cases hus : u = s
        · subst hus
          have hmem : Fin.natAdd m (0 : Fin 2) ∈ s' ∧ Fin.natAdd m (1 : Fin 2) ∈ s' :=
            ⟨hi0_s', hi1_s'⟩
          change permFinsetSign σ s' *
            (if Fin.natAdd m (0 : Fin 2) ∈ s' ∧ Fin.natAdd m (1 : Fin 2) ∈ s' then
              Pi.single (M := fun _ ↦ ℂ) t (1 : ℂ) t else 0) = _
          simp only [hmem.1, hmem.2, and_self, ↓reduceIte, Pi.single_eq_same, mul_one]
        · simp only [hus, ↓reduceIte]; split_ifs with hmem
          · have hne_t : (((u.map σ.symm.toEmbedding).erase (Fin.natAdd m 1)).erase
                (Fin.natAdd m 0)).preimage (Fin.castAdd 2)
                (Fin.castAdd_injective m 2).injOn ≠ t := fun heq ↦ by
              apply hus
              have hv_eq : ((u.map σ.symm.toEmbedding).erase i1).erase i0 = v := by
                have hu_lt : ∀ x ∈ ((u.map σ.symm.toEmbedding).erase i1).erase i0, x.val < m :=
                  fun x hx ↦ by
                    simp only [Finset.mem_erase] at hx
                    have hv0 : x.val ≠ m := fun h ↦ hx.1 (Fin.ext (by simp [i0, h]))
                    have hv1 : x.val ≠ m + 1 := fun h ↦ hx.2.1 (Fin.ext (by simp [i1, h]))
                    omega
                rw [← map_preimage_castAdd hu_lt, heq, ht_map]
              have hus' : u.map σ.symm.toEmbedding = s' := by
                have h0_u : i0 ∈ (u.map σ.symm.toEmbedding).erase i1 :=
                  Finset.mem_erase.mpr ⟨hi01, hmem.1⟩
                have h0_s : i0 ∈ s'.erase i1 := Finset.mem_erase.mpr ⟨hi01, hi0_s'⟩
                have he1 : (u.map σ.symm.toEmbedding).erase i1 = s'.erase i1 := by
                  rw [← Finset.insert_erase h0_u, ← Finset.insert_erase h0_s, hv_eq]
                rw [← Finset.insert_erase hmem.2, ← Finset.insert_erase hi1_s', he1]
              ext x; simpa [s', Finset.mem_map] using Finset.ext_iff.mp hus' (σ.symm x)
            rw [Pi.single_eq_of_ne hne_t, mul_zero]
          · rw [mul_zero]
      have hsign_cases : permFinsetSign σ s' = 1 ∨ permFinsetSign σ s' = -1 := by
        rcases Nat.even_or_odd (((s' ×ˢ s').filter (fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1)).card)
          with he | ho
        · left; change (-1 : ℂ) ^ _ = 1; exact he.neg_one_pow
        · right; change (-1 : ℂ) ^ _ = -1; exact ho.neg_one_pow
      rcases hsign_cases with hpos | hneg
      · exact ⟨y, by ext u; rw [hy_val u, hpos, Pi.single_apply]⟩
      · refine ⟨-y, ?_⟩
        ext u; rw [map_neg, Pi.neg_apply, hy_val u, hneg, Pi.single_apply]; split_ifs <;> simp

/-- **Exact Image of the Commutative Torus Chern Character**:
$\mathrm{range}(\mathrm{ch} : K_0(A_0(\mathbb{T}^n)) \to \Lambda^\bullet(\mathbb{C}^n))$
equals the lattice of integral even exterior forms. -/
theorem range_torusChernHom_zero (n : ℕ) (ω : ExtForm n) :
    (∃ x : StarProjection.OrderedK0 (TorusModel n 0),
        torusChernHom Matrix.isAlternating_zero x = ω) ↔
      IsIntegralEvenForm ω := by
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ isIntegralEvenForm_torusChernHom n x, fun hω ↦ ?_⟩
  let E : Finset (Finset (Fin n)) := Finset.univ.filter fun s : Finset (Fin n) ↦ Even s.card
  let z : Finset (Fin n) → ℤ := fun s ↦ if hs : Even s.card then (hω.2 s hs).choose else 0
  let b : Finset (Fin n) → StarProjection.OrderedK0 (TorusModel n 0) := fun s ↦
    if hs : Even s.card then (exists_k0_torusChernHom_single n s hs).choose else 0
  refine ⟨∑ s ∈ E, z s • b s, ?_⟩
  rw [map_sum]; ext u; rw [Finset.sum_apply]
  by_cases hu : Even u.card
  · have huE : u ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    rw [Finset.sum_eq_single u]
    · rw [map_zsmul, Pi.smul_apply]
      simp only [z, b, hu, ↓reduceDIte, (exists_k0_torusChernHom_single n u hu).choose_spec,
        Pi.single_eq_same, zsmul_eq_mul, mul_one]
      exact (hω.2 u hu).choose_spec.symm
    · intro s hs hne; have hse : Even s.card := (Finset.mem_filter.mp hs).2
      rw [map_zsmul, Pi.smul_apply]
      simp only [b, hse, ↓reduceDIte, (exists_k0_torusChernHom_single n s hse).choose_spec,
        Pi.single_eq_of_ne (Ne.symm hne), smul_zero]
    · intro hnot; exact absurd huE hnot
  · rw [hω.1 u (Nat.not_even_iff_odd.mp hu)]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hse : Even s.card := (Finset.mem_filter.mp hs).2; have hne : u ≠ s := fun h ↦ hu (h ▸ hse)
    rw [map_zsmul, Pi.smul_apply]
    simp only [b, hse, ↓reduceDIte, (exists_k0_torusChernHom_single n s hse).choose_spec,
      Pi.single_eq_of_ne hne, smul_zero]
end CommutativeChernImage
end CStarAlgebra
