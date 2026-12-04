module

public import PaperLib.Analysis.OperatorAlgebraClassification.PimsnerVoiculescu

/-!
# K₀ Bundle Bijectivity for Continuous Fields of Noncommutative Tori

Proves the Echterhoff–Lück–Phillips–Walters (ELPW) $K_0$-isomorphism theorem for continuous
$[0, 1]$-bundles of $n$-dimensional noncommutative tori via induction on the dimension $n$:

1. **Base case ($n = 0$)**: builds the universe-polymorphic model
   $(C([0, 1], \mathbb{C}_u), \mathbb{C}_u, \mathrm{ev}_t)$ using `ScalarCStar.{u}` and proves
   that $\mathrm{ev}_t$ is a homotopy equivalence on $[0, 1]$, hence bijective on both $K_0$ and
   $K_1$.
2. **Inductive step ($k \to k + 1$)**: restricts the alternating phase matrix $\theta$ to
   $\mathrm{Fin}\,k$, constructs the compatible twist automorphisms $\alpha_B$ on the $k$-torus
   bundle model and $\alpha_F$ on the $k$-torus fiber model, forms the crossed products by
   $\mathbb{Z}$, verifies the universal properties for dimension $k + 1$, and transfers $K_0$/$K_1$
   bijectivity of $\mathrm{ev}_t$ via `intCrossedProduct_map_k0_k1_bijective`.
3. **Comparison with any universal bundle**: identifies any universal continuous $[0, 1]$-bundle
   $(B, A_t, \mathrm{ev}_t)$ with the inductive model via canonical $\ast$-isomorphisms and
   concludes `Function.Bijective (StarProjection.OrderedK0.map ev)` via
   `NonUnitalK0.map_bijective_iff_orderedK0`.

## Main declarations

- `CStarAlgebra.elpw_torusBundle_k0_bijective`: ELPW $K_0$-isomorphism for universal continuous
  $[0, 1]$-bundles of $n$-dimensional noncommutative tori.
-/

@[expose] public section

namespace CStarAlgebra

section TorusBundleModel

universe u

/-! ### 1. Phase Functions, Unitaries, and Crossed-Product Centrality Helpers -/

/-- The scalar phase $\exp(2\pi i r) \in \mathbb{C}$. -/
private noncomputable def phaseScalar (r : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))

private lemma star_phaseScalar (r : ℝ) : star (phaseScalar r) = phaseScalar (-r) := by
  change star (Complex.exp _) = Complex.exp _
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg]
  ring

private lemma phaseScalar_add (r₁ r₂ : ℝ) :
    phaseScalar (r₁ + r₂) = phaseScalar r₁ * phaseScalar r₂ := by
  change Complex.exp _ = Complex.exp _ * Complex.exp _
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phaseScalar_zero : phaseScalar 0 = 1 := by
  change Complex.exp _ = 1
  simp

private lemma phaseScalar_star_mul (r : ℝ) : star (phaseScalar r) * phaseScalar r = 1 := by
  rw [star_phaseScalar, ← phaseScalar_add, neg_add_cancel, phaseScalar_zero]

private lemma phaseScalar_mul_star (r : ℝ) : phaseScalar r * star (phaseScalar r) = 1 := by
  rw [star_phaseScalar, ← phaseScalar_add, add_neg_cancel, phaseScalar_zero]

/-- Continuous phase function $s \mapsto \exp(2\pi i \theta_{jk}(s))$ on $[0, 1]$. -/
private noncomputable def modelPhase {k : ℕ} {θ : unitInterval → Matrix (Fin k) (Fin k) ℝ}
    (hθ : Continuous θ) (j l : Fin k) : C(unitInterval, ℂ) :=
  ⟨fun s ↦ phaseScalar (θ s j l),
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_apply l).comp ((continuous_apply j).comp hθ))))⟩

private lemma modelPhase_star_mul {k : ℕ} {θ : unitInterval → Matrix (Fin k) (Fin k) ℝ}
    (hθ : Continuous θ) (j l : Fin k) :
    star (modelPhase hθ j l) * modelPhase hθ j l = 1 := by
  ext s
  exact phaseScalar_star_mul (θ s j l)

private lemma modelPhase_mul_star {k : ℕ} {θ : unitInterval → Matrix (Fin k) (Fin k) ℝ}
    (hθ : Continuous θ) (j l : Fin k) :
    modelPhase hθ j l * star (modelPhase hθ j l) = 1 := by
  ext s
  exact phaseScalar_mul_star (θ s j l)

private lemma modelPhase_diag {k : ℕ} {θ : unitInterval → Matrix (Fin k) (Fin k) ℝ}
    (hθ : Continuous θ) (hdiag : ∀ s i, θ s i i = 0) (j : Fin k) :
    modelPhase hθ j j = 1 := by
  ext s
  change phaseScalar (θ s j j) = 1
  rw [hdiag s j, phaseScalar_zero]

private lemma modelPhase_swap {k : ℕ} {θ : unitInterval → Matrix (Fin k) (Fin k) ℝ}
    (hθ : Continuous θ) (hskew : ∀ s i j, θ s j i = -θ s i j) (j l : Fin k) :
    modelPhase hθ l j = star (modelPhase hθ j l) := by
  ext s
  change phaseScalar (θ s l j) = star (phaseScalar (θ s j l))
  rw [hskew s j l, star_phaseScalar]

/-- Pushforward of a unitary along a unital $\ast$-homomorphism. -/
private def mapUnitary {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) (u : unitary A) : unitary B :=
  ⟨f (u : A), by
    rw [Unitary.mem_iff]
    exact ⟨by rw [← map_star, ← map_mul, u.2.1, map_one],
      by rw [← map_star, ← map_mul, u.2.2, map_one]⟩⟩

private lemma mapUnitary_coe {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) (u : unitary A) : (mapUnitary f u : B) = f (u : A) := rfl

/-- Conjugation by a unitary $v \in \mathcal{U}(D)$ as a unital $\ast$-endomorphism of $D$. -/
private def conjByUnitary {D : Type*} [CStarAlgebra D] (v : unitary D) : D →⋆ₐ[ℂ] D where
  toFun d := (v : D) * d * star (v : D)
  map_one' := by rw [mul_one, v.2.2]
  map_mul' x y := by
    calc (v : D) * (x * y) * star (v : D)
        = (v : D) * x * (star (v : D) * (v : D)) * y * star (v : D) := by
          rw [v.2.1, mul_one]; simp only [mul_assoc]
      _ = ((v : D) * x * star (v : D)) * ((v : D) * y * star (v : D)) := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' x y := by rw [mul_add, add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, v.2.2]
  map_star' x := by simp only [star_mul, star_star, mul_assoc]

/-- Evaluation at $t \in [0, 1]$ on $C([0, 1], \mathbb{C})$ viewed into scalars of any unital
$C^*$-algebra $D$. -/
private def scalarEvalHom (D : Type*) [CStarAlgebra D] (t : unitInterval) :
    C(unitInterval, ℂ) →⋆ₐ[ℂ] D where
  toFun f := f t • (1 : D)
  map_one' := one_smul ℂ (1 : D)
  map_mul' f g := by
    change (f t * g t) • (1 : D) = (f t • (1 : D)) * (g t • (1 : D))
    rw [smul_mul_smul_comm, mul_one]
  map_zero' := zero_smul ℂ (1 : D)
  map_add' f g := add_smul (f t) (g t) (1 : D)
  commutes' c := (Algebra.algebraMap_eq_smul_one c).symm
  map_star' f := by
    change star (f t) • (1 : D) = star (f t • (1 : D))
    rw [star_smul, star_one]

/-- A central element of `A` fixed by `α` remains central in `IntCrossedProduct A α`. -/
private lemma ofA_comm_of_central_fixed {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}
    {c : A} (hcent : ∀ a : A, c * a = a * c) (hfix : α c = c)
    (x : IntCrossedProduct A α) :
    IntCrossedProduct.ofA A α c * x = x * IntCrossedProduct.ofA A α c := by
  have hU : IntCrossedProduct.ofA A α c * IntCrossedProduct.unitaryU A α =
      IntCrossedProduct.unitaryU A α * IntCrossedProduct.ofA A α c := by
    rw [IntCrossedProduct.unitaryU_mul_ofA, hfix]
  have hUstar : IntCrossedProduct.ofA A α c * star (IntCrossedProduct.unitaryU A α) =
      star (IntCrossedProduct.unitaryU A α) * IntCrossedProduct.ofA A α c := by
    calc IntCrossedProduct.ofA A α c * star (IntCrossedProduct.unitaryU A α)
        = (star (IntCrossedProduct.unitaryU A α) * IntCrossedProduct.unitaryU A α) *
            IntCrossedProduct.ofA A α c * star (IntCrossedProduct.unitaryU A α) := by
          rw [IntCrossedProduct.unitaryU_star_mul, one_mul]
      _ = star (IntCrossedProduct.unitaryU A α) *
            (IntCrossedProduct.unitaryU A α * IntCrossedProduct.ofA A α c) *
            star (IntCrossedProduct.unitaryU A α) := by simp only [mul_assoc]
      _ = star (IntCrossedProduct.unitaryU A α) * IntCrossedProduct.ofA A α c *
            (IntCrossedProduct.unitaryU A α * star (IntCrossedProduct.unitaryU A α)) := by
          rw [← hU]; simp only [mul_assoc]
      _ = star (IntCrossedProduct.unitaryU A α) * IntCrossedProduct.ofA A α c := by
          rw [IntCrossedProduct.unitaryU_mul_star, mul_one]
  have hpow : ∀ (u : IntCrossedProduct A α),
      IntCrossedProduct.ofA A α c * u = u * IntCrossedProduct.ofA A α c →
      ∀ k : ℕ, IntCrossedProduct.ofA A α c * u ^ k = u ^ k * IntCrossedProduct.ofA A α c := by
    intro u hu k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hu, ← mul_assoc]
  have hclosed : IsClosed {w : IntCrossedProduct A α |
      IntCrossedProduct.ofA A α c * w = w * IntCrossedProduct.ofA A α c} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  change x ∈ {w | IntCrossedProduct.ofA A α c * w = w * IntCrossedProduct.ofA A α c}
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact hclosed
  | ih f =>
    change IntCrossedProduct.ofA A α c * EnvelopingCStar.of (EnvelopingPre.ofPre f) =
      EnvelopingCStar.of (EnvelopingPre.ofPre f) * IntCrossedProduct.ofA A α c
    rw [CrossedPoly.eq_sum_single (EnvelopingPre.ofPre f), map_sum, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [IntCrossedProduct.of_single]
    have ha : IntCrossedProduct.ofA A α c *
        IntCrossedProduct.ofA A α ((EnvelopingPre.ofPre f).toFinsupp n) =
        IntCrossedProduct.ofA A α ((EnvelopingPre.ofPre f).toFinsupp n) *
          IntCrossedProduct.ofA A α c := by
      rw [← map_mul, ← map_mul, hcent]
    split_ifs
    · rw [← mul_assoc, ha, mul_assoc, hpow _ hU, ← mul_assoc]
    · rw [← mul_assoc, ha, mul_assoc, hpow _ hUstar, ← mul_assoc]

/-! ### 2. Bundled Inductive Model of a $k$-Torus $[0, 1]$-Bundle -/

/-- A concrete universe-`u` universal model of a $k$-dimensional noncommutative torus bundle
along $\theta$ and its fiber at $t \in [0, 1]$, together with proofs that the fiber evaluation
induces bijections on both $K_0$ and $K_1$. -/
private structure BundleModel.{v} {k : ℕ}
    (θ : unitInterval → Matrix (Fin k) (Fin k) ℝ)
    (hθ : Continuous θ) (t : unitInterval) where
  MB : Type v
  instMB : CStarAlgebra MB
  MF : Type v
  instMF : CStarAlgebra MF
  mev : MB →⋆ₐ[ℂ] MF
  mι : C(unitInterval, ℂ) →⋆ₐ[ℂ] MB
  mU : Fin k → unitary MB
  mcent : ∀ f b, mι f * b = b * mι f
  mevι : ∀ f, mev (mι f) = f t • (1 : MF)
  mrel : ∀ j l, (mU j : MB) * (mU l : MB) =
    mι (modelPhase hθ j l) * ((mU l : MB) * (mU j : MB))
  munivB : ∀ (D : Type v) [CStarAlgebra D]
      (ι' : C(unitInterval, ℂ) →⋆ₐ[ℂ] D) (V : Fin k → unitary D),
    (∀ f d, ι' f * d = d * ι' f) →
    (∀ j l, (V j : D) * (V l : D) = ι' (modelPhase hθ j l) * ((V l : D) * (V j : D))) →
    ∃! Φ : MB →⋆ₐ[ℂ] D, (∀ f, Φ (mι f) = ι' f) ∧ ∀ j, Φ (mU j : MB) = (V j : D)
  munivF : ∀ (D : Type v) [CStarAlgebra D] (v : Fin k → unitary D),
    (∀ j l, (v j : D) * (v l : D) = phaseScalar (θ t j l) • ((v l : D) * (v j : D))) →
    ∃! φ : MF →⋆ₐ[ℂ] D, ∀ j, φ (mev (mU j : MB)) = (v j : D)
  hk0 : Function.Bijective (NonUnitalK0.map mev.toNonUnitalStarAlgHom)
  hk1 : Function.Bijective (NonUnitalK1.map mev.toNonUnitalStarAlgHom)

attribute [local instance] BundleModel.instMB BundleModel.instMF

/-! ### 3. Base Case ($k = 0$): Homotopy Equivalence on $[0, 1]$ -/

private def convexUnitMap (s t : unitInterval) : C(unitInterval, unitInterval) where
  toFun r := ⟨(1 - (s : ℝ)) * (r : ℝ) + (s : ℝ) * (t : ℝ), by
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hr0 : (0 : ℝ) ≤ r := r.2.1
    have hr1 : (r : ℝ) ≤ 1 := r.2.2
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    exact ⟨by nlinarith, by nlinarith⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).add continuous_const) _

private def baseEval (t : unitInterval) :
    C(unitInterval, ScalarCStar.{u}) →⋆ₐ[ℂ] ScalarCStar.{u} where
  toFun g := g t
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

private noncomputable def baseConst :
    ScalarCStar.{u} →⋆ₐ[ℂ] C(unitInterval, ScalarCStar.{u}) where
  toFun c := ContinuousMap.const unitInterval c
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

private noncomputable def baseHomotopy (t s : unitInterval) :
    C(unitInterval, ScalarCStar.{u}) →⋆ₐ[ℂ] C(unitInterval, ScalarCStar.{u}) where
  toFun g := g.comp (convexUnitMap s t)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

private lemma baseHomotopy_continuous (t : unitInterval) (g : C(unitInterval, ScalarCStar.{u})) :
    Continuous fun s : unitInterval ↦ (baseHomotopy.{u} t s).toNonUnitalStarAlgHom g := by
  rw [Metric.continuous_iff]
  intro s₀ ε hε
  have huc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδpos, fun s hs ↦ ?_⟩
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (le_of_lt (half_pos hε))).mpr fun r ↦ ?_)
    (half_lt_self hε)
  refine le_of_lt (hδ ?_)
  change |(1 - (s : ℝ)) * (r : ℝ) + (s : ℝ) * (t : ℝ) -
      ((1 - (s₀ : ℝ)) * (r : ℝ) + (s₀ : ℝ) * (t : ℝ))| < δ
  have hfac : (1 - (s : ℝ)) * (r : ℝ) + (s : ℝ) * (t : ℝ) -
      ((1 - (s₀ : ℝ)) * (r : ℝ) + (s₀ : ℝ) * (t : ℝ)) =
      ((s : ℝ) - (s₀ : ℝ)) * ((t : ℝ) - (r : ℝ)) := by ring
  rw [hfac, abs_mul]
  have htr : |(t : ℝ) - (r : ℝ)| ≤ 1 := by
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hr0 : (0 : ℝ) ≤ r := r.2.1
    have hr1 : (r : ℝ) ≤ 1 := r.2.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hle : |(s : ℝ) - (s₀ : ℝ)| * |(t : ℝ) - (r : ℝ)| ≤ |(s : ℝ) - (s₀ : ℝ)| :=
    calc |(s : ℝ) - (s₀ : ℝ)| * |(t : ℝ) - (r : ℝ)|
        ≤ |(s : ℝ) - (s₀ : ℝ)| * 1 := mul_le_mul_of_nonneg_left htr (abs_nonneg _)
      _ = |(s : ℝ) - (s₀ : ℝ)| := mul_one _
  exact lt_of_le_of_lt hle hs

private lemma baseEval_k0_k1_bijective (t : unitInterval) :
    Function.Bijective (NonUnitalK0.map (baseEval.{u} t).toNonUnitalStarAlgHom) ∧
      Function.Bijective (NonUnitalK1.map (baseEval.{u} t).toNonUnitalStarAlgHom) := by
  have hH0 : (baseHomotopy.{u} t 0).toNonUnitalStarAlgHom =
      NonUnitalStarAlgHom.id ℂ C(unitInterval, ScalarCStar.{u}) := by
    ext g r _
    change g ⟨(1 - 0) * (r : ℝ) + 0 * (t : ℝ), _⟩ PUnit.unit = g r PUnit.unit
    have hpt : (⟨(1 - 0) * (r : ℝ) + 0 * (t : ℝ), by
        have := r.2.1; have := r.2.2; exact ⟨by linarith, by linarith⟩⟩ : unitInterval) = r :=
      Subtype.ext (by ring)
    rw [hpt]
  have hH1 : (baseHomotopy.{u} t 1).toNonUnitalStarAlgHom =
      baseConst.{u}.toNonUnitalStarAlgHom.comp (baseEval.{u} t).toNonUnitalStarAlgHom := by
    ext g r _
    change g ⟨(1 - 1) * (r : ℝ) + 1 * (t : ℝ), _⟩ PUnit.unit = g t PUnit.unit
    have hpt : (⟨(1 - 1) * (r : ℝ) + 1 * (t : ℝ), by
        have := t.2.1; have := t.2.2; exact ⟨by linarith, by linarith⟩⟩ : unitInterval) = t :=
      Subtype.ext (by ring)
    rw [hpt]
  have hcompR : (baseEval.{u} t).toNonUnitalStarAlgHom.comp baseConst.{u}.toNonUnitalStarAlgHom =
      NonUnitalStarAlgHom.id ℂ ScalarCStar.{u} :=
    NonUnitalStarAlgHom.ext fun _ ↦ rfl
  have hk0_L : (NonUnitalK0.map baseConst.{u}.toNonUnitalStarAlgHom).comp
      (NonUnitalK0.map (baseEval.{u} t).toNonUnitalStarAlgHom) =
      AddMonoidHom.id _ := by
    rw [← NonUnitalK0.map_comp, ← hH1,
      ← NonUnitalK0.map_eq_of_homotopy (baseHomotopy_continuous.{u} t), hH0, NonUnitalK0.map_id]
  have hk0_R : (NonUnitalK0.map (baseEval.{u} t).toNonUnitalStarAlgHom).comp
      (NonUnitalK0.map baseConst.{u}.toNonUnitalStarAlgHom) =
      AddMonoidHom.id _ := by
    rw [← NonUnitalK0.map_comp, hcompR, NonUnitalK0.map_id]
  have hk1_L : (NonUnitalK1.map baseConst.{u}.toNonUnitalStarAlgHom).comp
      (NonUnitalK1.map (baseEval.{u} t).toNonUnitalStarAlgHom) =
      AddMonoidHom.id _ := by
    rw [← NonUnitalK1.map_comp, ← hH1,
      ← NonUnitalK1.map_eq_of_homotopy (baseHomotopy_continuous.{u} t), hH0, NonUnitalK1.map_id]
  have hk1_R : (NonUnitalK1.map (baseEval.{u} t).toNonUnitalStarAlgHom).comp
      (NonUnitalK1.map baseConst.{u}.toNonUnitalStarAlgHom) =
      AddMonoidHom.id _ := by
    rw [← NonUnitalK1.map_comp, hcompR, NonUnitalK1.map_id]
  refine ⟨⟨Function.LeftInverse.injective
        (g := NonUnitalK0.map baseConst.{u}.toNonUnitalStarAlgHom) (DFunLike.congr_fun hk0_L),
      Function.RightInverse.surjective
        (g := NonUnitalK0.map baseConst.{u}.toNonUnitalStarAlgHom) (DFunLike.congr_fun hk0_R)⟩,
    ⟨Function.LeftInverse.injective
        (g := NonUnitalK1.map baseConst.{u}.toNonUnitalStarAlgHom) (DFunLike.congr_fun hk1_L),
      Function.RightInverse.surjective
        (g := NonUnitalK1.map baseConst.{u}.toNonUnitalStarAlgHom) (DFunLike.congr_fun hk1_R)⟩⟩

private noncomputable def baseLift :
    C(unitInterval, ℂ) →⋆ₐ[ℂ] C(unitInterval, ScalarCStar.{u}) where
  toFun f :=
    ⟨fun s ↦ BoundedContinuousFunction.const PUnit.{u + 1} (f s), by
      rw [Metric.continuous_iff]
      intro s₀ ε hε
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.mp f.continuous s₀ ε hε
      refine ⟨δ, hδpos, fun s hs ↦ ?_⟩
      refine lt_of_le_of_lt
        ((BoundedContinuousFunction.dist_le
          (dist_nonneg : 0 ≤ dist (f s) (f s₀))).mpr fun _ ↦ le_rfl)
        (hδ s hs)⟩
  map_one' := by ext _ _; rfl
  map_mul' _ _ := by ext _ _; rfl
  map_zero' := by ext _ _; rfl
  map_add' _ _ := by ext _ _; rfl
  commutes' _ := by ext _ _; simp [Algebra.algebraMap_eq_smul_one]
  map_star' _ := by ext _ _; rfl

private def baseUnlift : C(unitInterval, ScalarCStar.{u}) →⋆ₐ[ℂ] C(unitInterval, ℂ) where
  toFun g :=
    ⟨fun s ↦ g s PUnit.unit, by
      rw [Metric.continuous_iff]
      intro s₀ ε hε
      obtain ⟨δ, hδpos, hδ⟩ := Metric.continuous_iff.mp g.continuous s₀ ε hε
      exact ⟨δ, hδpos, fun s hs ↦
        lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist PUnit.unit) (hδ s hs)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := by ext _; simp [Algebra.algebraMap_eq_smul_one]
  map_star' _ := rfl

private lemma baseLift_baseUnlift (g : C(unitInterval, ScalarCStar.{u})) :
    baseLift.{u} (baseUnlift.{u} g) = g := by
  ext s ⟨⟩; rfl

private noncomputable def buildBaseModel (θ : unitInterval → Matrix (Fin 0) (Fin 0) ℝ)
    (hθ : Continuous θ) (t : unitInterval) : BundleModel.{u} θ hθ t where
  MB := C(unitInterval, ScalarCStar.{u})
  instMB := inferInstance
  MF := ScalarCStar.{u}
  instMF := inferInstance
  mev := baseEval.{u} t
  mι := baseLift.{u}
  mU := Fin.elim0
  mcent f g := by ext s _; exact mul_comm (f s) (g s PUnit.unit)
  mevι f := by ext _; change f t = f t * 1; rw [mul_one]
  mrel j := Fin.elim0 j
  munivB D _ ι' _ _ _ := by
    refine ⟨ι'.comp baseUnlift.{u},
      ⟨fun _ ↦ rfl, fun j ↦ Fin.elim0 j⟩, fun Ψ ⟨hΨ, _⟩ ↦ ?_⟩
    exact StarAlgHom.ext fun g ↦ by
      calc Ψ g = Ψ (baseLift.{u} (baseUnlift.{u} g)) := by rw [baseLift_baseUnlift]
        _ = ι' (baseUnlift.{u} g) := hΨ (baseUnlift.{u} g)
  munivF D _ _ _ := by
    let φ : ScalarCStar.{u} →⋆ₐ[ℂ] D :=
      { toFun := fun c ↦ c PUnit.unit • (1 : D)
        map_one' := one_smul ℂ (1 : D)
        map_mul' := fun x y ↦ by
          change (x PUnit.unit * y PUnit.unit) • (1 : D) =
            (x PUnit.unit • (1 : D)) * (y PUnit.unit • (1 : D))
          rw [smul_mul_smul_comm, mul_one]
        map_zero' := zero_smul ℂ (1 : D)
        map_add' := fun x y ↦ add_smul (x PUnit.unit) (y PUnit.unit) (1 : D)
        commutes' := fun z ↦ by
          change z • (1 : D) = algebraMap ℂ D z
          exact (Algebra.algebraMap_eq_smul_one z).symm
        map_star' := fun x ↦ by
          change star (x PUnit.unit) • (1 : D) = star (x PUnit.unit • (1 : D))
          rw [star_smul, star_one] }
    refine ⟨φ, fun j ↦ Fin.elim0 j, fun ψ _ ↦ StarAlgHom.ext fun c ↦ ?_⟩
    have hc : c = c PUnit.unit • (1 : ScalarCStar.{u}) := by
      ext ⟨⟩; change c PUnit.unit = c PUnit.unit * 1; rw [mul_one]
    conv_lhs => rw [hc]
    rw [map_smul ψ, map_one ψ]
    rfl
  hk0 := (baseEval_k0_k1_bijective.{u} t).1
  hk1 := (baseEval_k0_k1_bijective.{u} t).2

/-! ### 4. Inductive Step ($k \to k + 1$): Crossed-Product Extension -/

private abbrev subTheta {k : ℕ}
    (θ : unitInterval → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    unitInterval → Matrix (Fin k) (Fin k) ℝ :=
  fun s i j ↦ θ s i.castSucc j.castSucc

private lemma subTheta_continuous {k : ℕ}
    {θ : unitInterval → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hθ : Continuous θ) :
    Continuous (subTheta θ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply j.castSucc).comp ((continuous_apply i.castSucc).comp hθ)

private noncomputable def stepBundleAut {k : ℕ}
    (θ : unitInterval → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hθ : Continuous θ)
    {MB : Type u} [CStarAlgebra MB]
    (mι : C(unitInterval, ℂ) →⋆ₐ[ℂ] MB) (mU : Fin k → unitary MB)
    (mcent : ∀ f b, mι f * b = b * mι f)
    (mrel : ∀ j l, (mU j : MB) * (mU l : MB) =
      mι (modelPhase (subTheta_continuous hθ) j l) * ((mU l : MB) * (mU j : MB)))
    (munivB : ∀ (D : Type u) [CStarAlgebra D]
        (ι' : C(unitInterval, ℂ) →⋆ₐ[ℂ] D) (V : Fin k → unitary D),
      (∀ f d, ι' f * d = d * ι' f) →
      (∀ j l, (V j : D) * (V l : D) =
        ι' (modelPhase (subTheta_continuous hθ) j l) * ((V l : D) * (V j : D))) →
      ∃! Φ : MB →⋆ₐ[ℂ] D, (∀ f, Φ (mι f) = ι' f) ∧ ∀ j, Φ (mU j : MB) = (V j : D)) :
    { αB : MB ≃⋆ₐ[ℂ] MB //
      (∀ f, αB (mι f) = mι f) ∧
      ∀ j, αB (mU j : MB) =
        mι (modelPhase hθ (Fin.last k) j.castSucc) * (mU j : MB) } := by
  let hθ' := subTheta_continuous hθ
  let pB : Fin k → MB := fun j ↦ mι (modelPhase hθ (Fin.last k) j.castSucc)
  have hpB_star : ∀ j, star (pB j) * pB j = 1 := fun j ↦ by
    change star (mι _) * mι _ = 1
    rw [← map_star, ← map_mul, modelPhase_star_mul, map_one]
  have hpB_mul_star : ∀ j, pB j * star (pB j) = 1 := fun j ↦ by
    change mι _ * star (mι _) = 1
    rw [← map_star, ← map_mul, modelPhase_mul_star, map_one]
  have hpB_cent : ∀ j b, pB j * b = b * pB j := fun j b ↦ mcent _ b
  have hpB_star_cent : ∀ j b, star (pB j) * b = b * star (pB j) := fun j b ↦ by
    change star (mι _) * b = b * star (mι _)
    rw [← map_star]; exact mcent _ b
  let wB : Fin k → unitary MB := fun j ↦
    ⟨pB j * (mU j : MB), by
      rw [Unitary.mem_iff]
      refine ⟨?_, ?_⟩
      · calc star (pB j * (mU j : MB)) * (pB j * (mU j : MB))
            = star (mU j : MB) * (star (pB j) * pB j) * (mU j : MB) := by
              rw [star_mul]; simp only [mul_assoc]
          _ = 1 := by rw [hpB_star, mul_one, (mU j).2.1]
      · calc (pB j * (mU j : MB)) * star (pB j * (mU j : MB))
            = pB j * ((mU j : MB) * star (mU j : MB)) * star (pB j) := by
              rw [star_mul]; simp only [mul_assoc]
          _ = 1 := by rw [(mU j).2.2, mul_one, hpB_mul_star]⟩
  let wBinv : Fin k → unitary MB := fun j ↦
    ⟨star (pB j) * (mU j : MB), by
      rw [Unitary.mem_iff]
      refine ⟨?_, ?_⟩
      · calc star (star (pB j) * (mU j : MB)) * (star (pB j) * (mU j : MB))
            = star (mU j : MB) * (pB j * star (pB j)) * (mU j : MB) := by
              rw [star_mul, star_star]; simp only [mul_assoc]
          _ = 1 := by rw [hpB_mul_star, mul_one, (mU j).2.1]
      · calc (star (pB j) * (mU j : MB)) * star (star (pB j) * (mU j : MB))
            = star (pB j) * ((mU j : MB) * star (mU j : MB)) * pB j := by
              rw [star_mul, star_star]; simp only [mul_assoc]
          _ = 1 := by rw [(mU j).2.2, mul_one, hpB_star]⟩
  have hwB_rel : ∀ j l, (wB j : MB) * (wB l : MB) =
      mι (modelPhase hθ' j l) * ((wB l : MB) * (wB j : MB)) := fun j l ↦ by
    change (pB j * (mU j : MB)) * (pB l * (mU l : MB)) =
      mι (modelPhase hθ' j l) * ((pB l * (mU l : MB)) * (pB j * (mU j : MB)))
    calc (pB j * (mU j : MB)) * (pB l * (mU l : MB))
        = pB j * ((mU j : MB) * pB l) * (mU l : MB) := by simp only [mul_assoc]
      _ = pB j * pB l * ((mU j : MB) * (mU l : MB)) := by
          rw [← hpB_cent]; simp only [mul_assoc]
      _ = pB j * pB l * (mι (modelPhase hθ' j l) * ((mU l : MB) * (mU j : MB))) := by
          rw [mrel j l]
      _ = mι (modelPhase hθ' j l) * (pB l * ((mU l : MB) * pB j) * (mU j : MB)) := by
          rw [← hpB_cent j (mU l : MB)]
          have h1 : pB j * pB l = pB l * pB j := hpB_cent j (pB l)
          have h2 : mι (modelPhase hθ' j l) * (pB l * pB j) =
              (pB l * pB j) * mι (modelPhase hθ' j l) := mcent _ _
          rw [h1, ← mul_assoc, ← h2]; simp only [mul_assoc]
      _ = mι (modelPhase hθ' j l) * ((pB l * (mU l : MB)) * (pB j * (mU j : MB))) := by
          simp only [mul_assoc]
  have hwBinv_rel : ∀ j l, (wBinv j : MB) * (wBinv l : MB) =
      mι (modelPhase hθ' j l) * ((wBinv l : MB) * (wBinv j : MB)) := fun j l ↦ by
    change (star (pB j) * (mU j : MB)) * (star (pB l) * (mU l : MB)) =
      mι (modelPhase hθ' j l) *
        ((star (pB l) * (mU l : MB)) * (star (pB j) * (mU j : MB)))
    calc (star (pB j) * (mU j : MB)) * (star (pB l) * (mU l : MB))
        = star (pB j) * ((mU j : MB) * star (pB l)) * (mU l : MB) := by
          simp only [mul_assoc]
      _ = star (pB j) * star (pB l) * ((mU j : MB) * (mU l : MB)) := by
          rw [← hpB_star_cent]; simp only [mul_assoc]
      _ = star (pB j) * star (pB l) *
            (mι (modelPhase hθ' j l) * ((mU l : MB) * (mU j : MB))) := by
          rw [mrel j l]
      _ = mι (modelPhase hθ' j l) *
            (star (pB l) * ((mU l : MB) * star (pB j)) * (mU j : MB)) := by
          rw [← hpB_star_cent j (mU l : MB)]
          have h1 : star (pB j) * star (pB l) = star (pB l) * star (pB j) :=
            hpB_star_cent j (star (pB l))
          have h2 : mι (modelPhase hθ' j l) * (star (pB l) * star (pB j)) =
              (star (pB l) * star (pB j)) * mι (modelPhase hθ' j l) := mcent _ _
          rw [h1, ← mul_assoc, ← h2]; simp only [mul_assoc]
      _ = mι (modelPhase hθ' j l) *
            ((star (pB l) * (mU l : MB)) * (star (pB j) * (mU j : MB))) := by
          simp only [mul_assoc]
  have hαB_ex := munivB MB mι wB mcent hwB_rel
  let αBfwd : MB →⋆ₐ[ℂ] MB := Classical.choose hαB_ex
  have hαBfwd : (∀ f, αBfwd (mι f) = mι f) ∧
      ∀ j, αBfwd (mU j : MB) = pB j * (mU j : MB) :=
    (Classical.choose_spec hαB_ex).1
  have hαBinv_ex := munivB MB mι wBinv mcent hwBinv_rel
  let αBinv : MB →⋆ₐ[ℂ] MB := Classical.choose hαBinv_ex
  have hαBinv : (∀ f, αBinv (mι f) = mι f) ∧
      ∀ j, αBinv (mU j : MB) = star (pB j) * (mU j : MB) :=
    (Classical.choose_spec hαBinv_ex).1
  have hB_left : αBinv.comp αBfwd = StarAlgHom.id ℂ MB := by
    obtain ⟨_, _, huniq⟩ := munivB MB mι mU mcent mrel
    refine (huniq (αBinv.comp αBfwd)
        ⟨fun f ↦ by simp [hαBfwd.1, hαBinv.1], fun j ↦ ?_⟩).trans
      (huniq (StarAlgHom.id ℂ MB) ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩).symm
    change αBinv (αBfwd (mU j : MB)) = (mU j : MB)
    rw [hαBfwd.2, map_mul, hαBinv.1, hαBinv.2, ← mul_assoc, hpB_mul_star, one_mul]
  have hB_right : αBfwd.comp αBinv = StarAlgHom.id ℂ MB := by
    obtain ⟨_, _, huniq⟩ := munivB MB mι mU mcent mrel
    refine (huniq (αBfwd.comp αBinv)
        ⟨fun f ↦ by simp [hαBfwd.1, hαBinv.1], fun j ↦ ?_⟩).trans
      (huniq (StarAlgHom.id ℂ MB) ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩).symm
    change αBfwd (αBinv (mU j : MB)) = (mU j : MB)
    rw [hαBinv.2, map_mul, map_star, hαBfwd.1, hαBfwd.2, ← mul_assoc, hpB_star, one_mul]
  let αB : MB ≃⋆ₐ[ℂ] MB :=
    { toFun := αBfwd, invFun := αBinv, left_inv := DFunLike.congr_fun hB_left,
      right_inv := DFunLike.congr_fun hB_right, map_mul' := αBfwd.map_mul',
      map_add' := αBfwd.map_add', map_smul' := map_smul αBfwd, map_star' := αBfwd.map_star' }
  exact ⟨αB, hαBfwd⟩

private noncomputable def stepFiberAut {k : ℕ}
    (θ : unitInterval → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hθ : Continuous θ)
    (t : unitInterval)
    {MB : Type u} [CStarAlgebra MB] {MF : Type u} [CStarAlgebra MF]
    (mev : MB →⋆ₐ[ℂ] MF) (mι : C(unitInterval, ℂ) →⋆ₐ[ℂ] MB) (mU : Fin k → unitary MB)
    (mevι : ∀ f, mev (mι f) = f t • (1 : MF))
    (mrel : ∀ j l, (mU j : MB) * (mU l : MB) =
      mι (modelPhase (subTheta_continuous hθ) j l) * ((mU l : MB) * (mU j : MB)))
    (munivF : ∀ (D : Type u) [CStarAlgebra D] (v : Fin k → unitary D),
      (∀ j l, (v j : D) * (v l : D) = phaseScalar (subTheta θ t j l) • ((v l : D) * (v j : D))) →
      ∃! φ : MF →⋆ₐ[ℂ] D, ∀ j, φ (mev (mU j : MB)) = (v j : D)) :
    { αF : MF ≃⋆ₐ[ℂ] MF //
      ∀ j, αF (mev (mU j : MB)) =
        phaseScalar (θ t (Fin.last k) j.castSucc) • mev (mU j : MB) } := by
  let uF : Fin k → unitary MF := fun j ↦ mapUnitary mev (mU j)
  have huF_rel : ∀ j l, (uF j : MF) * (uF l : MF) =
      phaseScalar (subTheta θ t j l) • ((uF l : MF) * (uF j : MF)) := fun j l ↦ by
    change mev (mU j : MB) * mev (mU l : MB) = _
    rw [← map_mul, mrel j l, map_mul, mevι, map_mul, smul_mul_assoc, one_mul]
    rfl
  let cF : Fin k → ℂ := fun j ↦ phaseScalar (θ t (Fin.last k) j.castSucc)
  let wF : Fin k → unitary MF := fun j ↦
    ⟨cF j • (uF j : MF), by
      rw [Unitary.mem_iff]
      refine ⟨?_, ?_⟩
      · rw [star_smul, smul_mul_smul_comm, phaseScalar_star_mul, (uF j).2.1, one_smul]
      · rw [star_smul, smul_mul_smul_comm, phaseScalar_mul_star, (uF j).2.2, one_smul]⟩
  let wFinv : Fin k → unitary MF := fun j ↦
    ⟨star (cF j) • (uF j : MF), by
      rw [Unitary.mem_iff]
      refine ⟨?_, ?_⟩
      · rw [star_smul, star_star, smul_mul_smul_comm, phaseScalar_mul_star,
          (uF j).2.1, one_smul]
      · rw [star_smul, star_star, smul_mul_smul_comm, phaseScalar_star_mul,
          (uF j).2.2, one_smul]⟩
  have hwF_rel : ∀ j l, (wF j : MF) * (wF l : MF) =
      phaseScalar (subTheta θ t j l) • ((wF l : MF) * (wF j : MF)) := fun j l ↦ by
    change (cF j • (uF j : MF)) * (cF l • (uF l : MF)) =
      phaseScalar (subTheta θ t j l) • ((cF l • (uF l : MF)) * (cF j • (uF j : MF)))
    rw [smul_mul_smul_comm, smul_mul_smul_comm, huF_rel j l, smul_comm, mul_comm (cF j) (cF l)]
  have hwFinv_rel : ∀ j l, (wFinv j : MF) * (wFinv l : MF) =
      phaseScalar (subTheta θ t j l) • ((wFinv l : MF) * (wFinv j : MF)) := fun j l ↦ by
    change (star (cF j) • (uF j : MF)) * (star (cF l) • (uF l : MF)) =
      phaseScalar (subTheta θ t j l) •
        ((star (cF l) • (uF l : MF)) * (star (cF j) • (uF j : MF)))
    rw [smul_mul_smul_comm, smul_mul_smul_comm, huF_rel j l, smul_comm,
      mul_comm (star (cF j)) (star (cF l))]
  have hαF_ex := munivF MF wF hwF_rel
  let αFfwd : MF →⋆ₐ[ℂ] MF := Classical.choose hαF_ex
  have hαFfwd : ∀ j, αFfwd (mev (mU j : MB)) = cF j • mev (mU j : MB) :=
    (Classical.choose_spec hαF_ex).1
  have hαFinv_ex := munivF MF wFinv hwFinv_rel
  let αFinv : MF →⋆ₐ[ℂ] MF := Classical.choose hαFinv_ex
  have hαFinv : ∀ j, αFinv (mev (mU j : MB)) = star (cF j) • mev (mU j : MB) :=
    (Classical.choose_spec hαFinv_ex).1
  have hF_left : αFinv.comp αFfwd = StarAlgHom.id ℂ MF := by
    obtain ⟨_, _, huniq⟩ := munivF MF uF huF_rel
    refine (huniq (αFinv.comp αFfwd) fun j ↦ ?_).trans
      (huniq (StarAlgHom.id ℂ MF) fun _ ↦ rfl).symm
    change αFinv (αFfwd (mev (mU j : MB))) = mev (mU j : MB)
    rw [hαFfwd, map_smul, hαFinv, smul_smul, phaseScalar_mul_star, one_smul]
  have hF_right : αFfwd.comp αFinv = StarAlgHom.id ℂ MF := by
    obtain ⟨_, _, huniq⟩ := munivF MF uF huF_rel
    refine (huniq (αFfwd.comp αFinv) fun j ↦ ?_).trans
      (huniq (StarAlgHom.id ℂ MF) fun _ ↦ rfl).symm
    change αFfwd (αFinv (mev (mU j : MB))) = mev (mU j : MB)
    rw [hαFinv, map_smul, hαFfwd, smul_smul, phaseScalar_star_mul, one_smul]
  let αF : MF ≃⋆ₐ[ℂ] MF :=
    { toFun := αFfwd, invFun := αFinv, left_inv := DFunLike.congr_fun hF_left,
      right_inv := DFunLike.congr_fun hF_right, map_mul' := αFfwd.map_mul',
      map_add' := αFfwd.map_add', map_smul' := map_smul αFfwd, map_star' := αFfwd.map_star' }
  exact ⟨αF, hαFfwd⟩

private lemma stepModel_equiv {k : ℕ}
    (θ : unitInterval → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hθ : Continuous θ)
    (t : unitInterval)
    {MB : Type u} [CStarAlgebra MB] {MF : Type u} [CStarAlgebra MF]
    (mev : MB →⋆ₐ[ℂ] MF) (mι : C(unitInterval, ℂ) →⋆ₐ[ℂ] MB) (mU : Fin k → unitary MB)
    (mevι : ∀ f, mev (mι f) = f t • (1 : MF))
    (mrel : ∀ j l, (mU j : MB) * (mU l : MB) =
      mι (modelPhase (subTheta_continuous hθ) j l) * ((mU l : MB) * (mU j : MB)))
    (munivB : ∀ (D : Type u) [CStarAlgebra D]
        (ι' : C(unitInterval, ℂ) →⋆ₐ[ℂ] D) (V : Fin k → unitary D),
      (∀ f d, ι' f * d = d * ι' f) →
      (∀ j l, (V j : D) * (V l : D) =
        ι' (modelPhase (subTheta_continuous hθ) j l) * ((V l : D) * (V j : D))) →
      ∃! Φ : MB →⋆ₐ[ℂ] D, (∀ f, Φ (mι f) = ι' f) ∧ ∀ j, Φ (mU j : MB) = (V j : D))
    (αB : MB ≃⋆ₐ[ℂ] MB)
    (hαBι : ∀ f, αB (mι f) = mι f)
    (hαBU : ∀ j, αB (mU j : MB) =
      mι (modelPhase hθ (Fin.last k) j.castSucc) * (mU j : MB))
    (αF : MF ≃⋆ₐ[ℂ] MF)
    (hαFU : ∀ j, αF (mev (mU j : MB)) =
      phaseScalar (θ t (Fin.last k) j.castSucc) • mev (mU j : MB)) :
    ∀ b : MB, mev (αB b) = αF (mev b) := by
  let hθ' := subTheta_continuous hθ
  let cF : Fin k → ℂ := fun j ↦ phaseScalar (θ t (Fin.last k) j.castSucc)
  let uF : Fin k → unitary MF := fun j ↦ mapUnitary mev (mU j)
  have huF_rel : ∀ j l, (uF j : MF) * (uF l : MF) =
      phaseScalar (subTheta θ t j l) • ((uF l : MF) * (uF j : MF)) := fun j l ↦ by
    change mev (mU j : MB) * mev (mU l : MB) = _
    rw [← map_mul, mrel j l, map_mul, mevι, map_mul, smul_mul_assoc, one_mul]
    rfl
  let wF : Fin k → unitary MF := fun j ↦
    ⟨cF j • (uF j : MF), by
      rw [Unitary.mem_iff]
      refine ⟨?_, ?_⟩
      · rw [star_smul, smul_mul_smul_comm, phaseScalar_star_mul, (uF j).2.1, one_smul]
      · rw [star_smul, smul_mul_smul_comm, phaseScalar_mul_star, (uF j).2.2, one_smul]⟩
  have hwF_rel : ∀ j l, (wF j : MF) * (wF l : MF) =
      phaseScalar (subTheta θ t j l) • ((wF l : MF) * (wF j : MF)) := fun j l ↦ by
    change (cF j • (uF j : MF)) * (cF l • (uF l : MF)) =
      phaseScalar (subTheta θ t j l) • ((cF l • (uF l : MF)) * (cF j • (uF j : MF)))
    rw [smul_mul_smul_comm, smul_mul_smul_comm, huF_rel j l, smul_comm, mul_comm (cF j) (cF l)]
  have hcentS : ∀ f (d : MF), scalarEvalHom MF t f * d = d * scalarEvalHom MF t f :=
    fun f d ↦ by
      change (f t • (1 : MF)) * d = d * (f t • (1 : MF))
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have hrelS : ∀ j l, (wF j : MF) * (wF l : MF) =
      scalarEvalHom MF t (modelPhase hθ' j l) * ((wF l : MF) * (wF j : MF)) :=
    fun j l ↦ by
      rw [hwF_rel j l]
      change _ = (phaseScalar (subTheta θ t j l) • (1 : MF)) * ((wF l : MF) * (wF j : MF))
      rw [smul_mul_assoc (phaseScalar (subTheta θ t j l)) (1 : MF), one_mul]
  have heq : mev.comp αB.toStarAlgHom = αF.toStarAlgHom.comp mev := by
    obtain ⟨_, _, huniq⟩ := munivB MF (scalarEvalHom MF t) wF hcentS hrelS
    refine (huniq (mev.comp αB.toStarAlgHom) ⟨fun f ↦ ?_, fun j ↦ ?_⟩).trans
      (huniq (αF.toStarAlgHom.comp mev) ⟨fun f ↦ ?_, fun j ↦ ?_⟩).symm
    · change mev (αB (mι f)) = f t • 1
      rw [hαBι, mevι]
    · change mev (αB (mU j : MB)) = cF j • mev (mU j : MB)
      rw [hαBU, map_mul, mevι, smul_mul_assoc, one_mul]; rfl
    · change αF (mev (mι f)) = f t • 1
      rw [mevι, map_smul, map_one]
    · exact hαFU j
  exact DFunLike.congr_fun heq

private noncomputable def stepGenU {k : ℕ} {MB : Type u} [CStarAlgebra MB]
    (mU : Fin k → unitary MB) (αB : MB ≃⋆ₐ[ℂ] MB) :
    Fin (k + 1) → unitary (IntCrossedProduct MB αB) :=
  Fin.lastCases
    ⟨IntCrossedProduct.unitaryU MB αB,
      ⟨IntCrossedProduct.unitaryU_star_mul, IntCrossedProduct.unitaryU_mul_star⟩⟩
    (fun j ↦ mapUnitary (IntCrossedProduct.ofA MB αB) (mU j))

private lemma stepModel_univB {k : ℕ}
    (θ : unitInterval → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hθ : Continuous θ)
    {MB : Type u} [CStarAlgebra MB]
    (mι : C(unitInterval, ℂ) →⋆ₐ[ℂ] MB) (mU : Fin k → unitary MB)
    (munivB : ∀ (D : Type u) [CStarAlgebra D]
        (ι' : C(unitInterval, ℂ) →⋆ₐ[ℂ] D) (V : Fin k → unitary D),
      (∀ f d, ι' f * d = d * ι' f) →
      (∀ j l, (V j : D) * (V l : D) =
        ι' (modelPhase (subTheta_continuous hθ) j l) * ((V l : D) * (V j : D))) →
      ∃! Φ : MB →⋆ₐ[ℂ] D, (∀ f, Φ (mι f) = ι' f) ∧ ∀ j, Φ (mU j : MB) = (V j : D))
    (αB : MB ≃⋆ₐ[ℂ] MB)
    (hαBι : ∀ f, αB (mι f) = mι f)
    (hαBU : ∀ j, αB (mU j : MB) =
      mι (modelPhase hθ (Fin.last k) j.castSucc) * (mU j : MB))
    (D : Type u) [CStarAlgebra D]
    (ι' : C(unitInterval, ℂ) →⋆ₐ[ℂ] D) (V : Fin (k + 1) → unitary D)
    (hcentD : ∀ f d, ι' f * d = d * ι' f)
    (hrelD : ∀ j l, (V j : D) * (V l : D) = ι' (modelPhase hθ j l) * ((V l : D) * (V j : D))) :
    ∃! Φ : IntCrossedProduct MB αB →⋆ₐ[ℂ] D,
      (∀ f, Φ (((IntCrossedProduct.ofA MB αB).comp mι) f) = ι' f) ∧
      ∀ j, Φ (stepGenU mU αB j : IntCrossedProduct MB αB) = (V j : D) := by
  let hθ' := subTheta_continuous hθ
  have hph_sub : ∀ j l : Fin k,
      modelPhase hθ' j l = modelPhase hθ j.castSucc l.castSucc := fun _ _ ↦ rfl
  obtain ⟨Φ₀, ⟨hΦ₀ι, hΦ₀U⟩, hΦ₀uniq⟩ := munivB D ι' (fun j ↦ V j.castSucc) hcentD
    (fun j l ↦ hrelD j.castSucc l.castSucc)
  have hcov : ∀ b : MB,
      (V (Fin.last k) : D) * Φ₀ b = Φ₀ (αB b) * (V (Fin.last k) : D) := by
    have hconj : (conjByUnitary (V (Fin.last k))).comp Φ₀ = Φ₀.comp αB.toStarAlgHom := by
      have hVrel : ∀ j l, (mapUnitary (conjByUnitary (V (Fin.last k))) (V j.castSucc) : D) *
          (mapUnitary (conjByUnitary (V (Fin.last k))) (V l.castSucc) : D) =
          ι' (modelPhase hθ' j l) *
            ((mapUnitary (conjByUnitary (V (Fin.last k))) (V l.castSucc) : D) *
              (mapUnitary (conjByUnitary (V (Fin.last k))) (V j.castSucc) : D)) := fun j l ↦ by
        change conjByUnitary (V (Fin.last k)) (V j.castSucc : D) *
            conjByUnitary (V (Fin.last k)) (V l.castSucc : D) = _
        rw [← map_mul, hrelD j.castSucc l.castSucc, map_mul, map_mul]
        have hιfix : conjByUnitary (V (Fin.last k)) (ι' (modelPhase hθ' j l)) =
            ι' (modelPhase hθ' j l) := by
          change (V (Fin.last k) : D) * ι' _ * star (V (Fin.last k) : D) = _
          rw [← hcentD, mul_assoc, (V (Fin.last k)).2.2, mul_one]
        rw [← hph_sub j l, hιfix]
        rfl
      obtain ⟨_, _, huniqC⟩ := munivB D ι'
        (fun j ↦ mapUnitary (conjByUnitary (V (Fin.last k))) (V j.castSucc)) hcentD hVrel
      refine (huniqC ((conjByUnitary (V (Fin.last k))).comp Φ₀)
          ⟨fun f ↦ ?_, fun j ↦ ?_⟩).trans
        (huniqC (Φ₀.comp αB.toStarAlgHom) ⟨fun f ↦ ?_, fun j ↦ ?_⟩).symm
      · change (V (Fin.last k) : D) * Φ₀ (mι f) * star (V (Fin.last k) : D) = ι' f
        rw [hΦ₀ι, ← hcentD, mul_assoc, (V (Fin.last k)).2.2, mul_one]
      · change conjByUnitary (V (Fin.last k)) (Φ₀ (mU j : MB)) =
          conjByUnitary (V (Fin.last k)) (V j.castSucc : D)
        rw [hΦ₀U]
      · change Φ₀ (αB (mι f)) = ι' f
        rw [hαBι, hΦ₀ι]
      · change Φ₀ (αB (mU j : MB)) =
          (V (Fin.last k) : D) * (V j.castSucc : D) * star (V (Fin.last k) : D)
        rw [hαBU, map_mul, hΦ₀ι, hΦ₀U, hrelD (Fin.last k) j.castSucc, mul_assoc,
          mul_assoc, (V (Fin.last k)).2.2, mul_one]
    intro b
    have hb := DFunLike.congr_fun hconj b
    change (V (Fin.last k) : D) * Φ₀ b * star (V (Fin.last k) : D) = Φ₀ (αB b) at hb
    calc (V (Fin.last k) : D) * Φ₀ b
        = ((V (Fin.last k) : D) * Φ₀ b * star (V (Fin.last k) : D)) *
            (V (Fin.last k) : D) := by
          rw [mul_assoc, (V (Fin.last k)).2.1, mul_one]
      _ = Φ₀ (αB b) * (V (Fin.last k) : D) := by rw [hb]
  let Φ : IntCrossedProduct MB αB →⋆ₐ[ℂ] D :=
    IntCrossedProduct.lift Φ₀ (V (Fin.last k) : D)
      (V (Fin.last k)).2.1 (V (Fin.last k)).2.2 hcov
  refine ⟨Φ, ⟨fun f ↦ ?_, fun j ↦ ?_⟩, fun Ψ ⟨hΨι, hΨU⟩ ↦ ?_⟩
  · change IntCrossedProduct.lift Φ₀ _ _ _ _
      (IntCrossedProduct.ofA MB αB (mι f)) = ι' f
    rw [IntCrossedProduct.lift_ofA, hΦ₀ι]
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [stepGenU, Fin.lastCases_last]
      exact IntCrossedProduct.lift_unitaryU Φ₀ _ _ _ _
    · simp only [stepGenU, Fin.lastCases_castSucc]
      change IntCrossedProduct.lift Φ₀ _ _ _ _
        (IntCrossedProduct.ofA MB αB (mU j' : MB)) = _
      rw [IntCrossedProduct.lift_ofA, hΦ₀U]
  · have hΨ₀ : Ψ.comp (IntCrossedProduct.ofA MB αB) = Φ₀ :=
      hΦ₀uniq (Ψ.comp (IntCrossedProduct.ofA MB αB))
        ⟨hΨι, fun j' ↦ by simpa [stepGenU, mapUnitary_coe] using hΨU j'.castSucc⟩
    refine IntCrossedProduct.hom_ext (fun b ↦ ?_) ?_
    · rw [IntCrossedProduct.lift_ofA]
      exact DFunLike.congr_fun hΨ₀ b
    · rw [IntCrossedProduct.lift_unitaryU]
      simpa [stepGenU] using hΨU (Fin.last k)

private lemma stepModel_univF {k : ℕ}
    (θ : unitInterval → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (t : unitInterval)
    {MB : Type u} [CStarAlgebra MB] {MF : Type u} [CStarAlgebra MF]
    (mev : MB →⋆ₐ[ℂ] MF) (mU : Fin k → unitary MB)
    (munivF : ∀ (D : Type u) [CStarAlgebra D] (v : Fin k → unitary D),
      (∀ j l, (v j : D) * (v l : D) = phaseScalar (subTheta θ t j l) • ((v l : D) * (v j : D))) →
      ∃! φ : MF →⋆ₐ[ℂ] D, ∀ j, φ (mev (mU j : MB)) = (v j : D))
    (αB : MB ≃⋆ₐ[ℂ] MB) (αF : MF ≃⋆ₐ[ℂ] MF)
    (hαFU : ∀ j, αF (mev (mU j : MB)) =
      phaseScalar (θ t (Fin.last k) j.castSucc) • mev (mU j : MB))
    (hequiv : ∀ b : MB, mev (αB b) = αF (mev b))
    (D : Type u) [CStarAlgebra D] (v : Fin (k + 1) → unitary D)
    (hv : ∀ j l, (v j : D) * (v l : D) = phaseScalar (θ t j l) • ((v l : D) * (v j : D))) :
    ∃! φ : IntCrossedProduct MF αF →⋆ₐ[ℂ] D,
      ∀ j, φ (IntCrossedProduct.map mev hequiv
        (stepGenU mU αB j : IntCrossedProduct MB αB)) = (v j : D) := by
  obtain ⟨φ₀, hφ₀, hφ₀uniq⟩ := munivF D (fun j ↦ v j.castSucc)
    (fun j l ↦ hv j.castSucc l.castSucc)
  have hcov : ∀ a : MF,
      (v (Fin.last k) : D) * φ₀ a = φ₀ (αF a) * (v (Fin.last k) : D) := by
    have hconj : (conjByUnitary (v (Fin.last k))).comp φ₀ = φ₀.comp αF.toStarAlgHom := by
      have hvrel : ∀ j l, (mapUnitary (conjByUnitary (v (Fin.last k))) (v j.castSucc) : D) *
          (mapUnitary (conjByUnitary (v (Fin.last k))) (v l.castSucc) : D) =
          phaseScalar (subTheta θ t j l) •
            ((mapUnitary (conjByUnitary (v (Fin.last k))) (v l.castSucc) : D) *
              (mapUnitary (conjByUnitary (v (Fin.last k))) (v j.castSucc) : D)) := fun j l ↦ by
        change conjByUnitary (v (Fin.last k)) (v j.castSucc : D) *
            conjByUnitary (v (Fin.last k)) (v l.castSucc : D) = _
        rw [← map_mul, hv j.castSucc l.castSucc, map_smul, map_mul]
        rfl
      obtain ⟨_, _, huniqC⟩ := munivF D
        (fun j ↦ mapUnitary (conjByUnitary (v (Fin.last k))) (v j.castSucc)) hvrel
      refine (huniqC ((conjByUnitary (v (Fin.last k))).comp φ₀) fun j ↦ ?_).trans
        (huniqC (φ₀.comp αF.toStarAlgHom) fun j ↦ ?_).symm
      · change conjByUnitary (v (Fin.last k)) (φ₀ (mev (mU j : MB))) =
          conjByUnitary (v (Fin.last k)) (v j.castSucc : D)
        rw [hφ₀]
      · change φ₀ (αF (mev (mU j : MB))) =
          (v (Fin.last k) : D) * (v j.castSucc : D) * star (v (Fin.last k) : D)
        rw [hαFU, map_smul, hφ₀, hv (Fin.last k) j.castSucc, smul_mul_assoc, mul_assoc,
          (v (Fin.last k)).2.2, mul_one]
    intro a
    have ha := DFunLike.congr_fun hconj a
    change (v (Fin.last k) : D) * φ₀ a * star (v (Fin.last k) : D) = φ₀ (αF a) at ha
    calc (v (Fin.last k) : D) * φ₀ a
        = ((v (Fin.last k) : D) * φ₀ a * star (v (Fin.last k) : D)) *
            (v (Fin.last k) : D) := by
          rw [mul_assoc, (v (Fin.last k)).2.1, mul_one]
      _ = φ₀ (αF a) * (v (Fin.last k) : D) := by rw [ha]
  let φ : IntCrossedProduct MF αF →⋆ₐ[ℂ] D :=
    IntCrossedProduct.lift φ₀ (v (Fin.last k) : D)
      (v (Fin.last k)).2.1 (v (Fin.last k)).2.2 hcov
  refine ⟨φ, fun j ↦ ?_, fun ψ hψ ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [stepGenU, Fin.lastCases_last]
      rw [IntCrossedProduct.map_unitaryU]
      exact IntCrossedProduct.lift_unitaryU φ₀ _ _ _ _
    · simp only [stepGenU, Fin.lastCases_castSucc]
      change φ (IntCrossedProduct.map mev hequiv
          (IntCrossedProduct.ofA MB αB (mU j' : MB))) = _
      rw [IntCrossedProduct.map_ofA]
      change IntCrossedProduct.lift φ₀ _ _ _ _
          (IntCrossedProduct.ofA MF αF (mev (mU j' : MB))) = _
      rw [IntCrossedProduct.lift_ofA, hφ₀]
  · have hψ₀ : ψ.comp (IntCrossedProduct.ofA MF αF) = φ₀ :=
      hφ₀uniq (ψ.comp (IntCrossedProduct.ofA MF αF)) fun j' ↦ by
        have hj := hψ j'.castSucc
        simp only [stepGenU, Fin.lastCases_castSucc] at hj
        change ψ (IntCrossedProduct.map mev hequiv
            (IntCrossedProduct.ofA MB αB (mU j' : MB))) = _ at hj
        rwa [IntCrossedProduct.map_ofA] at hj
    refine IntCrossedProduct.hom_ext (fun a ↦ ?_) ?_
    · rw [IntCrossedProduct.lift_ofA]
      exact DFunLike.congr_fun hψ₀ a
    · rw [IntCrossedProduct.lift_unitaryU]
      have hlast := hψ (Fin.last k)
      simp only [stepGenU, Fin.lastCases_last] at hlast
      change ψ (IntCrossedProduct.map mev hequiv (IntCrossedProduct.unitaryU MB αB)) = _
        at hlast
      rwa [IntCrossedProduct.map_unitaryU] at hlast

private noncomputable def buildStepModelAux {k : ℕ}
    (θ : unitInterval → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hθ : Continuous θ)
    (hdiag : ∀ s i, θ s i i = 0) (hskew : ∀ s i j, θ s j i = -θ s i j)
    (t : unitInterval)
    {MB : Type u} [CStarAlgebra MB] {MF : Type u} [CStarAlgebra MF]
    (mev : MB →⋆ₐ[ℂ] MF) (mι : C(unitInterval, ℂ) →⋆ₐ[ℂ] MB) (mU : Fin k → unitary MB)
    (mcent : ∀ f b, mι f * b = b * mι f)
    (mevι : ∀ f, mev (mι f) = f t • (1 : MF))
    (mrel : ∀ j l, (mU j : MB) * (mU l : MB) =
      mι (modelPhase (subTheta_continuous hθ) j l) * ((mU l : MB) * (mU j : MB)))
    (munivB : ∀ (D : Type u) [CStarAlgebra D]
        (ι' : C(unitInterval, ℂ) →⋆ₐ[ℂ] D) (V : Fin k → unitary D),
      (∀ f d, ι' f * d = d * ι' f) →
      (∀ j l, (V j : D) * (V l : D) =
        ι' (modelPhase (subTheta_continuous hθ) j l) * ((V l : D) * (V j : D))) →
      ∃! Φ : MB →⋆ₐ[ℂ] D, (∀ f, Φ (mι f) = ι' f) ∧ ∀ j, Φ (mU j : MB) = (V j : D))
    (munivF : ∀ (D : Type u) [CStarAlgebra D] (v : Fin k → unitary D),
      (∀ j l, (v j : D) * (v l : D) = phaseScalar (subTheta θ t j l) • ((v l : D) * (v j : D))) →
      ∃! φ : MF →⋆ₐ[ℂ] D, ∀ j, φ (mev (mU j : MB)) = (v j : D))
    (hk0 : Function.Bijective (NonUnitalK0.map mev.toNonUnitalStarAlgHom))
    (hk1 : Function.Bijective (NonUnitalK1.map mev.toNonUnitalStarAlgHom)) :
    BundleModel.{u} θ hθ t := by
  let hθ' := subTheta_continuous hθ
  rcases stepBundleAut θ hθ mι mU mcent mrel munivB with ⟨αB, hαBι, hαBU⟩
  rcases stepFiberAut θ hθ t mev mι mU mevι mrel munivF with ⟨αF, hαFU⟩
  have hequiv : ∀ b : MB, mev (αB b) = αF (mev b) :=
    stepModel_equiv θ hθ t mev mι mU mevι mrel munivB αB hαBι hαBU αF hαFU
  let mι' : C(unitInterval, ℂ) →⋆ₐ[ℂ] IntCrossedProduct MB αB :=
    (IntCrossedProduct.ofA MB αB).comp mι
  have hmcent' : ∀ f x, mι' f * x = x * mι' f := fun f x ↦
    ofA_comm_of_central_fixed (mcent f) (hαBι f) x
  have hmevι' : ∀ f, IntCrossedProduct.map mev hequiv (mι' f) =
      f t • (1 : IntCrossedProduct MF αF) := fun f ↦ by
    change IntCrossedProduct.map mev hequiv (IntCrossedProduct.ofA MB αB (mι f)) = _
    rw [IntCrossedProduct.map_ofA, mevι, map_smul, map_one]
  have hmrel' : ∀ j l : Fin (k + 1),
      (stepGenU mU αB j : IntCrossedProduct MB αB) *
        (stepGenU mU αB l : IntCrossedProduct MB αB) =
      mι' (modelPhase hθ j l) *
        ((stepGenU mU αB l : IntCrossedProduct MB αB) *
          (stepGenU mU αB j : IntCrossedProduct MB αB)) := by
    intro j l
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · refine Fin.lastCases ?_ (fun l' ↦ ?_) l
      · simp only [stepGenU, Fin.lastCases_last, modelPhase_diag hθ hdiag, map_one, one_mul]
      · simp only [stepGenU, Fin.lastCases_last, Fin.lastCases_castSucc]
        change IntCrossedProduct.unitaryU MB αB *
            IntCrossedProduct.ofA MB αB (mU l' : MB) =
          mι' (modelPhase hθ (Fin.last k) l'.castSucc) *
            (IntCrossedProduct.ofA MB αB (mU l' : MB) * IntCrossedProduct.unitaryU MB αB)
        rw [IntCrossedProduct.unitaryU_mul_ofA, hαBU, map_mul, mul_assoc]
        rfl
    · refine Fin.lastCases ?_ (fun l' ↦ ?_) l
      · simp only [stepGenU, Fin.lastCases_last, Fin.lastCases_castSucc]
        have hrev : IntCrossedProduct.unitaryU MB αB *
            IntCrossedProduct.ofA MB αB (mU j' : MB) =
            mι' (modelPhase hθ (Fin.last k) j'.castSucc) *
              (IntCrossedProduct.ofA MB αB (mU j' : MB) *
                IntCrossedProduct.unitaryU MB αB) := by
          rw [IntCrossedProduct.unitaryU_mul_ofA, hαBU, map_mul, mul_assoc]
          rfl
        change IntCrossedProduct.ofA MB αB (mU j' : MB) *
            IntCrossedProduct.unitaryU MB αB =
          mι' (modelPhase hθ j'.castSucc (Fin.last k)) *
            (IntCrossedProduct.unitaryU MB αB * IntCrossedProduct.ofA MB αB (mU j' : MB))
        rw [hrev, ← mul_assoc, ← map_mul, modelPhase_swap hθ hskew (Fin.last k) j'.castSucc,
          modelPhase_star_mul, map_one, one_mul]
      · simp only [stepGenU, Fin.lastCases_castSucc]
        change IntCrossedProduct.ofA MB αB (mU j' : MB) *
            IntCrossedProduct.ofA MB αB (mU l' : MB) =
          IntCrossedProduct.ofA MB αB (mι (modelPhase hθ' j' l')) *
            (IntCrossedProduct.ofA MB αB (mU l' : MB) *
              IntCrossedProduct.ofA MB αB (mU j' : MB))
        rw [← map_mul, ← map_mul, ← map_mul, mrel j' l']
  have hbij := intCrossedProduct_map_k0_k1_bijective mev hequiv hk0 hk1
  exact
    { MB := IntCrossedProduct MB αB
      instMB := inferInstance
      MF := IntCrossedProduct MF αF
      instMF := inferInstance
      mev := IntCrossedProduct.map mev hequiv
      mι := mι'
      mU := stepGenU mU αB
      mcent := hmcent'
      mevι := hmevι'
      mrel := hmrel'
      munivB := fun D _ ι' V hcentD hrelD ↦
        stepModel_univB θ hθ mι mU munivB αB hαBι hαBU D ι' V hcentD hrelD
      munivF := fun D _ v hv ↦
        stepModel_univF θ t mev mU munivF αB αF hαFU hequiv D v hv
      hk0 := hbij.1
      hk1 := hbij.2 }

private noncomputable def buildStepModel {k : ℕ}
    (θ : unitInterval → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (hθ : Continuous θ)
    (hdiag : ∀ s i, θ s i i = 0) (hskew : ∀ s i j, θ s j i = -θ s i j)
    (t : unitInterval) :
    BundleModel.{u} (subTheta θ) (subTheta_continuous hθ) t → BundleModel.{u} θ hθ t
  | ⟨MB, instMB, MF, instMF, mev, mι, mU, mcent, mevι, mrel, munivB, munivF, hk0, hk1⟩ =>
    @buildStepModelAux.{u} k θ hθ hdiag hskew t MB instMB MF instMF
      mev mι mU mcent mevι mrel munivB munivF hk0 hk1

private noncomputable def buildModel : ∀ (k : ℕ)
    (θ : unitInterval → Matrix (Fin k) (Fin k) ℝ) (hθ : Continuous θ)
    (_hdiag : ∀ s i, θ s i i = 0) (_hskew : ∀ s i j, θ s j i = -θ s i j)
    (t : unitInterval), BundleModel.{u} θ hθ t
  | 0, θ, hθ, _, _, t => buildBaseModel.{u} θ hθ t
  | k + 1, θ, hθ, hdiag, hskew, t =>
      buildStepModel.{u} θ hθ hdiag hskew t
        (buildModel k (subTheta θ) (subTheta_continuous hθ)
          (fun s i ↦ hdiag s i.castSucc)
          (fun s i j ↦ hskew s i.castSucc j.castSucc) t)

/-! ### 5. Main Bundle $K_0$-Bijectivity Theorem -/

/-- **ELPW $K_0$-isomorphism for universal continuous $[0, 1]$-bundles of $n$-dimensional
noncommutative tori**: for any universal bundle $(B, A, \mathrm{ev}_t)$ over $[0, 1]$ with
continuous alternating phase matrix $\theta$, the induced map
$K_0(\mathrm{ev}_t) : K_0(B) \to_+ K_0(A)$ is bijective. -/
theorem elpw_torusBundle_k0_bijective.{v}
    {n : ℕ} {θ : unitInterval → Matrix (Fin n) (Fin n) ℝ}
    (hθ : Continuous θ)
    (hdiag : ∀ s i, θ s i i = 0) (hskew : ∀ s i j, θ s j i = -θ s i j)
    {B : Type v} [CStarAlgebra B]
    {A : Type v} [CStarAlgebra A]
    (t : unitInterval)
    (ev : B →⋆ₐ[ℂ] A)
    (ι : C(unitInterval, ℂ) →⋆ₐ[ℂ] B)
    (U : Fin n → unitary B)
    (phase : Fin n → Fin n → C(unitInterval, ℂ))
    (hphase : ∀ j l s, phase j l s = Complex.exp (2 * Real.pi * Complex.I * θ s j l))
    (hcent : ∀ f b, ι f * b = b * ι f)
    (hevι : ∀ f, ev (ι f) = f t • (1 : A))
    (hrel : ∀ j l, (U j : B) * (U l : B) = ι (phase j l) * ((U l : B) * (U j : B)))
    (hunivB : ∀ (D : Type v) [CStarAlgebra D]
        (ι' : C(unitInterval, ℂ) →⋆ₐ[ℂ] D) (V : Fin n → unitary D),
      (∀ f d, ι' f * d = d * ι' f) →
      (∀ j l, (V j : D) * (V l : D) = ι' (phase j l) * ((V l : D) * (V j : D))) →
      ∃! Φ : B →⋆ₐ[ℂ] D, (∀ f, Φ (ι f) = ι' f) ∧ ∀ j, Φ (U j : B) = (V j : D))
    (hunivA : ∀ (D : Type v) [CStarAlgebra D] (v : Fin n → unitary D),
      (∀ j l, (v j : D) * (v l : D) =
        Complex.exp (2 * Real.pi * Complex.I * θ t j l) • ((v l : D) * (v j : D))) →
      ∃! φ : A →⋆ₐ[ℂ] D, ∀ j, φ (ev (U j : B)) = (v j : D)) :
    Function.Bijective (StarProjection.OrderedK0.map ev) := by
  have hph_eq : ∀ j l, phase j l = modelPhase hθ j l := fun j l ↦
    ContinuousMap.ext fun s ↦ hphase j l s
  let M := buildModel.{v} n θ hθ hdiag hskew t
  -- Canonical isomorphism eB : B ≃⋆ₐ[ℂ] M.MB
  have hB1 := hunivB M.MB M.mι M.mU M.mcent (fun j l ↦ by rw [hph_eq]; exact M.mrel j l)
  let ΦB : B →⋆ₐ[ℂ] M.MB := Classical.choose hB1
  have hΦB : (∀ f, ΦB (ι f) = M.mι f) ∧ ∀ j, ΦB (U j : B) = (M.mU j : M.MB) :=
    (Classical.choose_spec hB1).1
  have hB2 := M.munivB B ι U hcent (fun j l ↦ by rw [← hph_eq]; exact hrel j l)
  let ΨB : M.MB →⋆ₐ[ℂ] B := Classical.choose hB2
  have hΨB : (∀ f, ΨB (M.mι f) = ι f) ∧ ∀ j, ΨB (M.mU j : M.MB) = (U j : B) :=
    (Classical.choose_spec hB2).1
  have hΨΦB : ΨB.comp ΦB = StarAlgHom.id ℂ B := by
    obtain ⟨_, _, huniq⟩ := hunivB B ι U hcent hrel
    exact (huniq (ΨB.comp ΦB)
        ⟨fun f ↦ by simp [hΦB.1, hΨB.1], fun j ↦ by simp [hΦB.2, hΨB.2]⟩).trans
      (huniq (StarAlgHom.id ℂ B) ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩).symm
  have hΦΨB : ΦB.comp ΨB = StarAlgHom.id ℂ M.MB := by
    obtain ⟨_, _, huniq⟩ := M.munivB M.MB M.mι M.mU M.mcent M.mrel
    exact (huniq (ΦB.comp ΨB)
        ⟨fun f ↦ by simp [hΦB.1, hΨB.1], fun j ↦ by simp [hΦB.2, hΨB.2]⟩).trans
      (huniq (StarAlgHom.id ℂ M.MB) ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩).symm
  let eB : B ≃⋆ₐ[ℂ] M.MB :=
    { toFun := ΦB, invFun := ΨB, left_inv := DFunLike.congr_fun hΨΦB,
      right_inv := DFunLike.congr_fun hΦΨB, map_mul' := ΦB.map_mul',
      map_add' := ΦB.map_add', map_smul' := map_smul ΦB, map_star' := ΦB.map_star' }
  -- Canonical isomorphism eA : A ≃⋆ₐ[ℂ] M.MF
  have hArel : ∀ j l, (mapUnitary ev (U j) : A) * (mapUnitary ev (U l) : A) =
      phaseScalar (θ t j l) •
        ((mapUnitary ev (U l) : A) * (mapUnitary ev (U j) : A)) := fun j l ↦ by
    change ev (U j : B) * ev (U l : B) = _
    rw [← map_mul, hrel j l, map_mul, hevι, map_mul, smul_mul_assoc, one_mul, hphase j l t]
    rfl
  have hMrel : ∀ j l, (mapUnitary M.mev (M.mU j) : M.MF) * (mapUnitary M.mev (M.mU l) : M.MF) =
      Complex.exp (2 * Real.pi * Complex.I * θ t j l) •
        ((mapUnitary M.mev (M.mU l) : M.MF) * (mapUnitary M.mev (M.mU j) : M.MF)) := fun j l ↦ by
    change M.mev (M.mU j : M.MB) * M.mev (M.mU l : M.MB) = _
    rw [← map_mul, M.mrel j l, map_mul, M.mevι, map_mul, smul_mul_assoc, one_mul]
    rfl
  have hA1 := hunivA M.MF (fun j ↦ mapUnitary M.mev (M.mU j)) hMrel
  let ΦA : A →⋆ₐ[ℂ] M.MF := Classical.choose hA1
  have hΦA : ∀ j, ΦA (ev (U j : B)) = M.mev (M.mU j : M.MB) := (Classical.choose_spec hA1).1
  have hA2 := M.munivF A (fun j ↦ mapUnitary ev (U j)) hArel
  let ΨA : M.MF →⋆ₐ[ℂ] A := Classical.choose hA2
  have hΨA : ∀ j, ΨA (M.mev (M.mU j : M.MB)) = ev (U j : B) := (Classical.choose_spec hA2).1
  have hΨΦA : ΨA.comp ΦA = StarAlgHom.id ℂ A := by
    obtain ⟨_, _, huniq⟩ := hunivA A (fun j ↦ mapUnitary ev (U j)) hArel
    exact (huniq (ΨA.comp ΦA) fun j ↦ by simp [hΦA, hΨA, mapUnitary_coe]).trans
      (huniq (StarAlgHom.id ℂ A) fun _ ↦ rfl).symm
  have hΦΨA : ΦA.comp ΨA = StarAlgHom.id ℂ M.MF := by
    obtain ⟨_, _, huniq⟩ := M.munivF M.MF (fun j ↦ mapUnitary M.mev (M.mU j)) hMrel
    exact (huniq (ΦA.comp ΨA) fun j ↦ by simp [hΦA, hΨA, mapUnitary_coe]).trans
      (huniq (StarAlgHom.id ℂ M.MF) fun _ ↦ rfl).symm
  let eA : A ≃⋆ₐ[ℂ] M.MF :=
    { toFun := ΦA, invFun := ΨA, left_inv := DFunLike.congr_fun hΨΦA,
      right_inv := DFunLike.congr_fun hΦΨA, map_mul' := ΦA.map_mul',
      map_add' := ΦA.map_add', map_smul' := map_smul ΦA, map_star' := ΦA.map_star' }
  -- Commutativity eA ∘ ev = M.mev ∘ eB
  have hsq : eA.toStarAlgHom.comp ev = M.mev.comp eB.toStarAlgHom := by
    have hcentS : ∀ f (d : M.MF), scalarEvalHom M.MF t f * d = d * scalarEvalHom M.MF t f :=
      fun f d ↦ by
        change (f t • (1 : M.MF)) * d = d * (f t • (1 : M.MF))
        rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    have hrelS : ∀ j l, (mapUnitary M.mev (M.mU j) : M.MF) * (mapUnitary M.mev (M.mU l) : M.MF) =
        scalarEvalHom M.MF t (phase j l) *
          ((mapUnitary M.mev (M.mU l) : M.MF) *
            (mapUnitary M.mev (M.mU j) : M.MF)) := fun j l ↦ by
      rw [hMrel j l]
      change _ = (phase j l t • (1 : M.MF)) * _
      rw [smul_mul_assoc, one_mul, hphase j l t]
    obtain ⟨_, _, huniq⟩ := hunivB M.MF (scalarEvalHom M.MF t)
      (fun j ↦ mapUnitary M.mev (M.mU j)) hcentS hrelS
    refine (huniq (eA.toStarAlgHom.comp ev) ⟨fun f ↦ ?_, fun j ↦ hΦA j⟩).trans
      (huniq (M.mev.comp eB.toStarAlgHom) ⟨fun f ↦ ?_, fun j ↦ ?_⟩).symm
    · change ΦA (ev (ι f)) = f t • 1
      rw [hevι, map_smul, map_one]
    · change M.mev (ΦB (ι f)) = f t • 1
      rw [hΦB.1, M.mevι]
    · change M.mev (ΦB (U j : B)) = M.mev (M.mU j : M.MB)
      rw [hΦB.2]
  -- Transfer K₀ bijectivity along eB, eA and convert to StarProjection.OrderedK0
  have hnu : Function.Bijective (NonUnitalK0.map ev.toNonUnitalStarAlgHom) := by
    have hcomm : (NonUnitalK0.map (starAlgEquivToNonUnital eA) :
          NonUnitalK0 A → NonUnitalK0 M.MF) ∘ NonUnitalK0.map ev.toNonUnitalStarAlgHom =
        (NonUnitalK0.map M.mev.toNonUnitalStarAlgHom : NonUnitalK0 M.MB → NonUnitalK0 M.MF) ∘
          NonUnitalK0.map (starAlgEquivToNonUnital eB) := by
      funext x
      simp only [Function.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp]
      exact DFunLike.congr_fun
        (NonUnitalK0.map_congr (fun b ↦ DFunLike.congr_fun hsq b)) x
    have heA : Function.Bijective (NonUnitalK0.map (starAlgEquivToNonUnital eA)) :=
      (NonUnitalK0.congr eA).bijective
    have heB : Function.Bijective (NonUnitalK0.map (starAlgEquivToNonUnital eB)) :=
      (NonUnitalK0.congr eB).bijective
    exact (Function.Bijective.of_comp_iff' heA _).mp (hcomm ▸ M.hk0.comp heB)
  exact (NonUnitalK0.map_bijective_iff_orderedK0 ev.toNonUnitalStarAlgHom).mp hnu

end TorusBundleModel

end CStarAlgebra

end
