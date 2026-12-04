module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.PerverseSheaves.WeilPurity
public import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
public import Mathlib.LinearAlgebra.Trace

import PaperLib.AlgebraicGeometry.PerverseSheaves.WeilConjectures
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Sharpness Counterexamples for Dwork Rationality and Grothendieck–Lefschetz

Under standard Lean axioms, hypothesis-sharpness counterexamples accompanying
`PaperLib.AlgebraicGeometry.PerverseSheaves.GrothendieckLefschetz`:

1. **`QuasiCompact` sharpness for Dwork rationality**: the infinite disjoint union
   $\coprod_{n \ge 0} \mathrm{Spec}\,\mathbb{F}_{2^{2^n}} \to \mathrm{Spec}\,\mathbb{F}_2$
   (`galoisFieldTwoPowCoproduct`, `galoisFieldTwoPowCoproductToSpec`) is separated and locally of
   finite type yet not quasi-compact (`not_quasiCompact_galoisFieldTwoPowCoproductToSpec`); its
   Hasse–Weil zeta series satisfies $(1 - X) Z(X) = Z(X^2)$
   (`one_sub_X_mul_hasseWeilZeta_galoisFieldTwoPowCoproductToSpec`), forcing irrationality
   (`not_dwork_rational_of_coproduct_galoisField_two_pow`).
2. **Dimension and properness sharpness for the Grothendieck–Lefschetz trace formula**: over any
   finite field `k`, both $\mathbb{P}^1_k$ and $\mathbb{A}^1_k$ have connected geometric base
   change and therefore $\mathrm{Tr}(\mathrm{Frob} \mid H^0) = 1$, refuting the `d = 0` trace
   formula (`not_grothendieck_lefschetz_dim_zero_projectiveLine`,
   `not_grothendieck_lefschetz_dim_zero_affineLine`).

## Main declarations

* `AlgebraicGeometry.galoisFieldTwoPowCoproduct`,
  `AlgebraicGeometry.galoisFieldTwoPowCoproduct_def`,
  `AlgebraicGeometry.galoisFieldTwoPowCoproductToSpec`,
  `AlgebraicGeometry.galoisFieldTwoPowCoproductToSpec_def`,
  `AlgebraicGeometry.instLocallyOfFiniteTypeGaloisFieldTwoPowCoproductToSpec`,
  `AlgebraicGeometry.instIsSeparatedGaloisFieldTwoPowCoproductToSpec`,
  `AlgebraicGeometry.not_quasiCompact_galoisFieldTwoPowCoproductToSpec`,
  `AlgebraicGeometry.extensionPointCount_galoisFieldTwoPowCoproductToSpec_two_mul_add_one`,
  `AlgebraicGeometry.extensionPointCount_galoisFieldTwoPowCoproductToSpec_two_mul`,
  `AlgebraicGeometry.one_sub_X_mul_hasseWeilZeta_galoisFieldTwoPowCoproductToSpec`,
  `AlgebraicGeometry.not_dwork_rational_of_coproduct_galoisField_two_pow`,
  `AlgebraicGeometry.not_grothendieck_lefschetz_dim_zero_projectiveLine`,
  `AlgebraicGeometry.not_grothendieck_lefschetz_dim_zero_affineLine`
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open scoped Polynomial PowerSeries

universe u

namespace AlgebraicGeometry

/-- The infinite disjoint union $\coprod_{n \ge 0} \mathrm{Spec}\,\mathbb{F}_{2^{2^n}}$ over
`Spec (.of (ZMod 2))`: separated and locally of finite type, yet not quasi-compact. -/
noncomputable def galoisFieldTwoPowCoproduct : Scheme.{0} :=
  ∐ (fun n : ℕ ↦ Spec (.of (GaloisField 2 (2 ^ n))))

/-- Definitional expansion of `AlgebraicGeometry.galoisFieldTwoPowCoproduct`. -/
theorem galoisFieldTwoPowCoproduct_def :
    galoisFieldTwoPowCoproduct = ∐ (fun n : ℕ ↦ Spec (.of (GaloisField 2 (2 ^ n)))) := rfl

/-- Structure morphism $\coprod_{n \ge 0} \mathrm{Spec}\,\mathbb{F}_{2^{2^n}} \to
\mathrm{Spec}\,\mathbb{F}_2$. -/
noncomputable def galoisFieldTwoPowCoproductToSpec :
    galoisFieldTwoPowCoproduct ⟶ Spec (.of (ZMod 2)) :=
  Limits.Sigma.desc fun n : ℕ ↦
    Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (GaloisField 2 (2 ^ n))))

/-- Definitional expansion of `AlgebraicGeometry.galoisFieldTwoPowCoproductToSpec`. -/
theorem galoisFieldTwoPowCoproductToSpec_def :
    galoisFieldTwoPowCoproductToSpec = Limits.Sigma.desc fun n : ℕ ↦
      Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (GaloisField 2 (2 ^ n)))) := rfl

/-- `galoisFieldTwoPowCoproductToSpec` is locally of finite type. -/
scoped instance instLocallyOfFiniteTypeGaloisFieldTwoPowCoproductToSpec :
    LocallyOfFiniteType galoisFieldTwoPowCoproductToSpec := by
  rw [galoisFieldTwoPowCoproductToSpec_def]
  let f : ℕ → Scheme.{0} := fun n ↦ Spec (.of (GaloisField 2 (2 ^ n)))
  have haff : ∀ n : (sigmaOpenCover f).I₀, IsAffine ((sigmaOpenCover f).X n) :=
    fun n : ℕ ↦ inferInstanceAs (IsAffine (Spec (.of (GaloisField 2 (2 ^ n)))))
  refine HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType)
    (sigmaOpenCover f) fun (n : ℕ) ↦ ?_
  have : IsAffine ((sigmaOpenCover f).X n) := haff n
  refine (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)
    (f := (sigmaOpenCover f).f n ≫ Limits.Sigma.desc _)).mp ?_
  change LocallyOfFiniteType (Sigma.ι f n ≫ Limits.Sigma.desc _)
  rw [Sigma.ι_comp_desc, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  have : Module.Finite (ZMod 2) (GaloisField 2 (2 ^ n)) := .of_finite
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- `galoisFieldTwoPowCoproductToSpec` is separated. -/
scoped instance instIsSeparatedGaloisFieldTwoPowCoproductToSpec :
    IsSeparated galoisFieldTwoPowCoproductToSpec := by
  dsimp only [galoisFieldTwoPowCoproductToSpec, galoisFieldTwoPowCoproduct]
  let f : ℕ → Scheme.{0} := fun n ↦ Spec (.of (GaloisField 2 (2 ^ n)))
  let a : ∐ f ⟶ Spec (.of (ZMod 2)) := Limits.Sigma.desc fun n : ℕ ↦
    Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (GaloisField 2 (2 ^ n))))
  change IsSeparated a
  refine ⟨IsZariskiLocalAtTarget.of_openCover
    (Scheme.Pullback.openCoverOfLeftRight (sigmaOpenCover f) (sigmaOpenCover f) a a) ?_⟩
  change ∀ p : ℕ × ℕ, _; rintro ⟨i, j⟩
  change IsClosedImmersion (pullback.snd (pullback.diagonal a)
    (pullback.map (Sigma.ι f i ≫ a) (Sigma.ι f j ≫ a) a a
      (Sigma.ι f i) (Sigma.ι f j) (𝟙 _) (Category.comp_id _) (Category.comp_id _)))
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    (f := (pullbackDiagonalMapIdIso (Sigma.ι f i) (Sigma.ι f j) a).inv) _).mp ?_
  by_cases hij : i = j
  · subst hij
    refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
      (f := pullback.diagonal (Sigma.ι f i)) _).mp ?_
    rw [← pullback.diagonal_comp]
    have : IsSeparated (Sigma.ι f i ≫ a) := by rw [Sigma.ι_comp_desc]; infer_instance
    infer_instance
  · have : IsEmpty (pullback (Sigma.ι f i) (Sigma.ι f j) : Scheme.{0}) :=
      isEmpty_pullback_sigmaι_of_ne f hij
    infer_instance

/-- `galoisFieldTwoPowCoproductToSpec` is NOT quasi-compact. -/
theorem not_quasiCompact_galoisFieldTwoPowCoproductToSpec :
    ¬ QuasiCompact galoisFieldTwoPowCoproductToSpec := by
  intro hqc
  let f : ℕ → Scheme.{0} := fun n ↦ Spec (.of (GaloisField 2 (2 ^ n)))
  have hcomp : CompactSpace galoisFieldTwoPowCoproduct :=
    QuasiCompact.compactSpace_of_compactSpace galoisFieldTwoPowCoproductToSpec
  obtain ⟨t, ht⟩ := (@isCompact_univ _ _ hcomp).elim_finite_subcover
    (fun n ↦ Set.range (Sigma.ι f n : f n ⟶ galoisFieldTwoPowCoproduct))
    (fun n ↦ (Sigma.ι f n).isOpenEmbedding.isOpen_range) fun x _ ↦ by
      obtain ⟨⟨n, y⟩, hxy⟩ := (sigmaMk f).surjective x
      exact Set.mem_iUnion.mpr ⟨n, y, by rw [← sigmaMk_mk, hxy]⟩
  let N : ℕ := t.sup id + 1
  let pt : f N := IsLocalRing.closedPoint (GaloisField 2 (2 ^ N))
  obtain ⟨m, hm, y, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ ((Sigma.ι f N) pt)))
  have hNm : m = N := congrArg Sigma.fst ((sigmaι_eq_iff f m N y pt).mp hy)
  have hle : m ≤ t.sup id := Finset.le_sup (f := id) hm
  omega

private noncomputable def rationalPointCoproductEquiv
    (E : Type) [Field E] [Algebra (ZMod 2) E] :
    galoisFieldTwoPowCoproductToSpec.RationalPoint E ≃
      Σ n : ℕ, (GaloisField 2 (2 ^ n) →ₐ[ZMod 2] E) := by
  classical
  let f : ℕ → Scheme.{0} := fun n ↦ Spec (.of (GaloisField 2 (2 ^ n)))
  let a : ∐ f ⟶ Spec (.of (ZMod 2)) := Limits.Sigma.desc fun n ↦
    Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (GaloisField 2 (2 ^ n))))
  change a.RationalPoint E ≃ Σ n : ℕ, (GaloisField 2 (2 ^ n) →ₐ[ZMod 2] E)
  let ptE : Spec (.of E) := IsLocalRing.closedPoint E
  let toIdx (x : a.RationalPoint E) : ℕ := ((sigmaMk f).symm (x.hom ptE)).1
  have hmem (x : a.RationalPoint E) :
      Set.range x.hom ⊆ Set.range (Sigma.ι f (toIdx x) : f (toIdx x) ⟶ ∐ f) := by
    rintro _ ⟨p, rfl⟩; rw [Subsingleton.elim p ptE]
    exact ⟨((sigmaMk f).symm (x.hom ptE)).2, by
      rw [← sigmaMk_mk, Sigma.eta]; exact (sigmaMk f).apply_symm_apply (x.hom ptE)⟩
  let liftHom (x : a.RationalPoint E) : Spec (.of E) ⟶ Spec (.of (GaloisField 2 (2 ^ toIdx x))) :=
    IsOpenImmersion.lift (Sigma.ι f (toIdx x)) x.hom (hmem x)
  have hlift_comm (x : a.RationalPoint E) :
      liftHom x ≫ Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (GaloisField 2 (2 ^ toIdx x)))) =
        Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) E)) := by
    have hdesc := Sigma.ι_comp_desc (fun n : ℕ ↦
      Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (GaloisField 2 (2 ^ n))))) (toIdx x)
    rw [← hdesc, ← Category.assoc, IsOpenImmersion.lift_fac]
    exact x.comp_eq
  refine
    { toFun := fun x ↦ ⟨toIdx x, Scheme.Hom.rationalPointSpecEquivAlgHom
        (Scheme.Hom.RationalPoint.mk (liftHom x) (hlift_comm x))⟩
      invFun := fun ⟨n, φ⟩ ↦
        let p := Scheme.Hom.rationalPointSpecEquivAlgHom.symm φ
        Scheme.Hom.RationalPoint.mk (p.hom ≫ Sigma.ι f n)
          (by rw [Category.assoc, Sigma.ι_comp_desc]; exact p.comp_eq)
      left_inv := fun x ↦ by
        ext1; dsimp only; rw [Equiv.symm_apply_apply]
        exact IsOpenImmersion.lift_fac (Sigma.ι f (toIdx x)) x.hom (hmem x)
      right_inv := fun ⟨n, φ⟩ ↦ by
        let p := Scheme.Hom.rationalPointSpecEquivAlgHom.symm φ
        let x : a.RationalPoint E := Scheme.Hom.RationalPoint.mk (p.hom ≫ Sigma.ι f n)
          (by rw [Category.assoc, Sigma.ι_comp_desc]; exact p.comp_eq)
        have hidx : toIdx x = n := by
          dsimp only [toIdx, x]
          rw [Scheme.Hom.RationalPoint.mk_hom, Scheme.Hom.comp_apply, ← sigmaMk_mk,
            Homeomorph.symm_apply_apply]
        have haux : ∀ (m : ℕ)
            (q : (Spec.map (CommRingCat.ofHom
              (algebraMap (ZMod 2) (GaloisField 2 (2 ^ m))))).RationalPoint E)
            (hm : m = n), q.hom ≫ Sigma.ι f m = p.hom ≫ Sigma.ι f n →
            (⟨m, Scheme.Hom.rationalPointSpecEquivAlgHom q⟩ :
              Σ i : ℕ, (GaloisField 2 (2 ^ i) →ₐ[ZMod 2] E)) = ⟨n, φ⟩ := by
          rintro m q rfl hq; congr 1
          apply Scheme.Hom.rationalPointSpecEquivAlgHom.symm.injective
          rw [Equiv.symm_apply_apply]; ext1; exact (cancel_mono (Sigma.ι f m)).mp hq
        exact haux (toIdx x) (Scheme.Hom.RationalPoint.mk (liftHom x) (hlift_comm x)) hidx
          (IsOpenImmersion.lift_fac _ _ _) }

private theorem extensionPointCount_galoisFieldTwoPowCoproductToSpec (m : ℕ) (hm : 1 ≤ m) :
    galoisFieldTwoPowCoproductToSpec.extensionPointCount m =
      ∑ n ∈ (Finset.range (m + 1)).filter (fun n ↦ 2 ^ n ∣ m), 2 ^ n := by
  classical
  let : CharP (ZMod 2) (ringChar (ZMod 2)) := ringChar.charP (ZMod 2)
  let : NeZero m := ⟨by omega⟩
  let E := ULift.{0} (FiniteField.Extension (ZMod 2) (ringChar (ZMod 2)) m)
  have hfinE : Module.finrank (ZMod 2) E = m := by
    rw [(ULift.algEquiv (R := ZMod 2)
      (A := FiniteField.Extension (ZMod 2) (ringChar (ZMod 2)) m)).toLinearEquiv.finrank_eq,
      FiniteField.finrank_extension]
  have hfin_gal (n : ℕ) : Module.finrank (ZMod 2) (GaloisField 2 (2 ^ n)) = 2 ^ n :=
    GaloisField.finrank 2 (pow_ne_zero n two_ne_zero)
  have : Algebra.IsAlgebraic (ZMod 2) E := Algebra.IsAlgebraic.of_finite _ _
  let S : Finset ℕ := (Finset.range (m + 1)).filter (fun n ↦ 2 ^ n ∣ m)
  have hmemS (n : ℕ) (hdvd : 2 ^ n ∣ m) : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (by have := Nat.le_of_dvd (by omega) hdvd; have := Nat.lt_two_pow_self (n := n); omega), hdvd⟩
  let eS : (Σ n : ℕ, (GaloisField 2 (2 ^ n) →ₐ[ZMod 2] E)) ≃
      (Σ n : S, (GaloisField 2 (2 ^ n.1) →ₐ[ZMod 2] E)) :=
    { toFun := fun ⟨n, φ⟩ ↦ ⟨⟨n, hmemS n <| by
        rw [← hfin_gal n, ← hfinE]
        exact (FiniteField.nonempty_algHom_iff_finrank_dvd (F := ZMod 2)).mp ⟨φ⟩⟩, φ⟩
      invFun := fun ⟨n, φ⟩ ↦ ⟨n.1, φ⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let : ∀ n : S, Fintype (GaloisField 2 (2 ^ n.1) →ₐ[ZMod 2] E) := fun n ↦
    have : Finite (GaloisField 2 (2 ^ n.1) →ₐ[ZMod 2] E) :=
      Finite.of_injective (fun φ ↦ (φ : GaloisField 2 (2 ^ n.1) → E))
        fun _ _ h ↦ AlgHom.ext (congrFun h)
    Fintype.ofFinite _
  rw [galoisFieldTwoPowCoproductToSpec.extensionPointCount_of_neZero m,
    ← Scheme.Hom.natCard_rationalPoint, Nat.card_congr ((rationalPointCoproductEquiv E).trans eS),
    Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.univ_eq_attach]
  refine Finset.sum_bij (fun (p : {n // n ∈ S}) _ ↦ p.1) (fun p _ ↦ p.2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun n hn ↦ ⟨⟨n, hn⟩, Finset.mem_attach _ _, rfl⟩)
    fun p _ ↦ by
      rw [← Nat.card_eq_fintype_card, FiniteField.natCard_algHom_of_finrank_dvd
        (by rw [hfin_gal, hfinE]; exact (Finset.mem_filter.mp p.2).2), hfin_gal]

/-- At odd indices `2 * k + 1`, `galoisFieldTwoPowCoproductToSpec` has `1` rational point. -/
theorem extensionPointCount_galoisFieldTwoPowCoproductToSpec_two_mul_add_one (k : ℕ) :
    galoisFieldTwoPowCoproductToSpec.extensionPointCount (2 * k + 1) = 1 := by
  rw [extensionPointCount_galoisFieldTwoPowCoproductToSpec (2 * k + 1) (by omega),
    show (Finset.range (2 * k + 1 + 1)).filter (fun n ↦ 2 ^ n ∣ 2 * k + 1) = {0} by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      refine ⟨?_, by rintro rfl; exact ⟨by omega, one_dvd _⟩⟩
      rintro ⟨_, hdvd⟩; rcases n with _ | n; · rfl
      have h2 : 2 ∣ 2 * k + 1 := (dvd_pow_self 2 (Nat.succ_ne_zero n)).trans hdvd; omega,
    Finset.sum_singleton, pow_zero]

/-- At positive even indices `2 * k` (`k ≥ 1`), `c (2 * k) = 1 + 2 * c k`. -/
theorem extensionPointCount_galoisFieldTwoPowCoproductToSpec_two_mul {k : ℕ} (hk : 1 ≤ k) :
    galoisFieldTwoPowCoproductToSpec.extensionPointCount (2 * k) =
      1 + 2 * galoisFieldTwoPowCoproductToSpec.extensionPointCount k := by
  rw [extensionPointCount_galoisFieldTwoPowCoproductToSpec (2 * k) (by omega),
    extensionPointCount_galoisFieldTwoPowCoproductToSpec k hk]
  let S2 := (Finset.range (2 * k + 1)).filter (fun n ↦ 2 ^ n ∣ 2 * k)
  let S1 := (Finset.range (k + 1)).filter (fun n ↦ 2 ^ n ∣ k)
  have hS2 : S2 = insert 0 (S1.image Nat.succ) := by
    ext n
    simp only [S2, S1, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨_, hdvd⟩; rcases n with _ | n; · exact Or.inl rfl
      refine Or.inr ⟨n, ⟨?_, ?_⟩, rfl⟩
      · have h1 := Nat.le_of_dvd (by omega) hdvd; have h2 := Nat.lt_two_pow_self (n := n)
        rw [pow_succ'] at h1; omega
      · rw [pow_succ'] at hdvd; exact (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hdvd
    · rintro (rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
      · exact ⟨by omega, one_dvd _⟩
      · refine ⟨by omega, ?_⟩; rw [pow_succ']; exact mul_dvd_mul_left 2 hj2
  rw [show (Finset.range (2 * k + 1)).filter (fun n ↦ 2 ^ n ∣ 2 * k) = S2 from rfl, hS2,
    Finset.sum_insert (by simp), pow_zero, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h),
    Finset.mul_sum]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ'])

private lemma coeff_subst_X_sq {A : Type*} [CommRing A] (g : A⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (g.subst (PowerSeries.X ^ 2 : A⟦X⟧)) =
      if Even n then PowerSeries.coeff (n / 2) g else 0 := by
  rw [PowerSeries.coeff_subst_eq_sum_range g (by simp) n]
  simp_rw [show ∀ d : ℕ, PowerSeries.coeff d g •
      PowerSeries.coeff n ((PowerSeries.X ^ 2 : A⟦X⟧) ^ d) =
        if n = 2 * d then PowerSeries.coeff d g else 0 from fun d ↦ by
      rw [← pow_mul, PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]]
  by_cases hev : Even n
  · rcases hev with ⟨k, rfl⟩
    simp only [show Even (k + k) from ⟨k, rfl⟩, ↓reduceIte, show (k + k) / 2 = k by omega]
    rw [Finset.sum_eq_single k]
    · simp [two_mul]
    · intro d _ hdk; simp [show k + k ≠ 2 * d by omega]
    · intro hk; exact absurd (Finset.mem_range.mpr (by omega)) hk
  · simp only [hev, ↓reduceIte]
    exact Finset.sum_eq_zero fun d _ ↦ by simp [show n ≠ 2 * d from fun h ↦ hev ⟨d, by omega⟩]

/-- Functional equation `(1 - X) * Z(X) = Z(X ^ 2)` for `galoisFieldTwoPowCoproductToSpec`. -/
theorem one_sub_X_mul_hasseWeilZeta_galoisFieldTwoPowCoproductToSpec :
    (1 - PowerSeries.X) * galoisFieldTwoPowCoproductToSpec.hasseWeilZeta =
      galoisFieldTwoPowCoproductToSpec.hasseWeilZeta.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧) := by
  let Z := galoisFieldTwoPowCoproductToSpec.hasseWeilZeta
  let g : ℚ⟦X⟧ := PowerSeries.mk fun n ↦
    (n : ℚ)⁻¹ * (galoisFieldTwoPowCoproductToSpec.extensionPointCount n : ℚ)
  have hZ_subst : Z.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧) =
      (PowerSeries.exp ℚ).subst (g.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧)) := by
    rw [show Z = (PowerSeries.exp ℚ).subst g by
      simp [Z, g, Scheme.Hom.hasseWeilZeta_def, PowerSeries.seqZeta_def, smul_eq_mul],
      PowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [g]))
        (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp))]
  have hconst_lhs : PowerSeries.constantCoeff ((1 - PowerSeries.X) * Z) = 1 := by
    rw [map_mul, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero, one_mul,
      galoisFieldTwoPowCoproductToSpec.constantCoeff_hasseWeilZeta]
  have hconst_g2 : PowerSeries.constantCoeff (g.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_subst_X_sq]; simp [g]
  refine (PowerSeries.logOf_inj hconst_lhs
    (by rw [hZ_subst, PowerSeries.constantCoeff_subst_exp hconst_g2])).mp ?_
  rw [PowerSeries.logOf_mul (by simp) galoisFieldTwoPowCoproductToSpec.constantCoeff_hasseWeilZeta,
    hZ_subst, PowerSeries.logOf_subst_exp hconst_g2,
    show PowerSeries.logOf (1 - (PowerSeries.X : ℚ⟦X⟧)) =
      PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • -(1 : ℚ) ^ n by
      simpa using PowerSeries.logOf_one_sub_C_mul_X (1 : ℚ),
    galoisFieldTwoPowCoproductToSpec.logOf_hasseWeilZeta]
  ext n; rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, coeff_subst_X_sq]
  rcases n with _ | n
  · simp [g]
  · by_cases hev : Even (n + 1)
    · rcases hev with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by omega
      simp only [show Even (n + 1) from ⟨k, hk⟩, ↓reduceIte, show (n + 1) / 2 = k by omega,
        g, PowerSeries.coeff_mk]
      rw [show n + 1 = 2 * k by omega,
        extensionPointCount_galoisFieldTwoPowCoproductToSpec_two_mul hk1]
      simp only [one_pow, smul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk_ne]; ring
    · rcases Nat.not_even_iff_odd.mp hev with ⟨k, hk⟩
      simp only [hev, ↓reduceIte]
      rw [hk, extensionPointCount_galoisFieldTwoPowCoproductToSpec_two_mul_add_one]
      simp [smul_eq_mul]

private lemma toPowerSeries_subst_X_sq (p : Polynomial ℚ) :
    p.toPowerSeries.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧) =
      (p.comp (Polynomial.X ^ 2)).toPowerSeries := by
  have hhas : PowerSeries.HasSubst (PowerSeries.X ^ 2 : ℚ⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.coe_add, Polynomial.add_comp, Polynomial.coe_add, PowerSeries.subst_add hhas,
      hp, hq]
  | monomial n a =>
    rw [show (Polynomial.monomial n a).toPowerSeries = PowerSeries.C a * PowerSeries.X ^ n by
        ext k; rw [Polynomial.coeff_coe, Polynomial.coeff_monomial, PowerSeries.coeff_C_mul_X_pow]
        split_ifs <;> simp_all,
      show ((Polynomial.monomial n a).comp (Polynomial.X ^ 2)).toPowerSeries =
          PowerSeries.C a * (PowerSeries.X ^ 2) ^ n by
        rw [Polynomial.monomial_comp]
        change Polynomial.coeToPowerSeries.ringHom (Polynomial.C a * (Polynomial.X ^ 2) ^ n) = _
        simp,
      PowerSeries.subst_mul hhas, PowerSeries.subst_C, PowerSeries.subst_pow hhas,
      PowerSeries.subst_X hhas]; rfl

private lemma rootMultiplicity_one_comp_X_sq (r : Polynomial ℚ) (hr : r ≠ 0) :
    (r.comp (Polynomial.X ^ 2)).rootMultiplicity 1 = r.rootMultiplicity 1 := by
  set k := r.rootMultiplicity 1
  obtain ⟨s, hr_eq, hs1⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr 1
  have hcomp : r.comp (Polynomial.X ^ 2) =
      (Polynomial.X - Polynomial.C 1) ^ k *
        ((Polynomial.X + 1) ^ k * s.comp (Polynomial.X ^ 2)) := by
    have h1 : (Polynomial.X - Polynomial.C (1 : ℚ)).comp (Polynomial.X ^ 2) =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X + 1) := by
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_one]; ring
    conv_lhs => rw [hr_eq, Polynomial.mul_comp, Polynomial.pow_comp, h1, mul_pow]
    ring
  have hne : ((Polynomial.X + 1) ^ k * s.comp (Polynomial.X ^ 2)).eval 1 ≠ 0 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp, one_pow]
    exact mul_ne_zero (pow_ne_zero k (by norm_num)) fun h0 ↦ hs1 (Polynomial.dvd_iff_isRoot.mpr h0)
  rw [hcomp, Polynomial.rootMultiplicity_mul (mul_ne_zero
      (pow_ne_zero k (Polynomial.X_sub_C_ne_zero 1)) fun h0 ↦
        hne (by rw [h0, Polynomial.eval_zero])),
    Polynomial.rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hroot ↦ absurd hroot hne, add_zero]

/-- **standard Lean axioms `QuasiCompact` sharpness counterexample for
`dwork_hasseWeilZeta_rational`**:
`galoisFieldTwoPowCoproductToSpec` is separated and locally of finite type over
`Spec (.of (ZMod 2))`, yet its Hasse–Weil zeta series is irrational. -/
theorem not_dwork_rational_of_coproduct_galoisField_two_pow :
    ¬ ∃ P Q : Polynomial ℤ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧
        (Q.map (Int.castRingHom ℚ)).toPowerSeries *
            galoisFieldTwoPowCoproductToSpec.hasseWeilZeta =
          (P.map (Int.castRingHom ℚ)).toPowerSeries := by
  rintro ⟨P, Q, hP0, hQ0, hrat⟩
  let p : Polynomial ℚ := P.map (Int.castRingHom ℚ)
  let q : Polynomial ℚ := Q.map (Int.castRingHom ℚ)
  change q.toPowerSeries * galoisFieldTwoPowCoproductToSpec.hasseWeilZeta = p.toPowerSeries at hrat
  have hp_ne : p ≠ 0 := fun h ↦ by have := congrArg (·.coeff 0) h; simp [p, hP0] at this
  have hq_ne : q ≠ 0 := fun h ↦ by have := congrArg (·.coeff 0) h; simp [q, hQ0] at this
  have hhas : PowerSeries.HasSubst (PowerSeries.X ^ 2 : ℚ⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hsub := congrArg (fun s : ℚ⟦X⟧ ↦ s.subst (PowerSeries.X ^ 2 : ℚ⟦X⟧)) hrat
  rw [PowerSeries.subst_mul hhas, toPowerSeries_subst_X_sq, toPowerSeries_subst_X_sq,
    ← one_sub_X_mul_hasseWeilZeta_galoisFieldTwoPowCoproductToSpec] at hsub
  have hpoly : q.comp (Polynomial.X ^ 2) * (1 - Polynomial.X) * p = p.comp (Polynomial.X ^ 2) * q :=
    Polynomial.coe_injective (R := ℚ) <| by
      calc
        (q.comp (Polynomial.X ^ 2) * (1 - Polynomial.X) * p).toPowerSeries
            = (q.comp (Polynomial.X ^ 2)).toPowerSeries *
                ((1 - PowerSeries.X) * galoisFieldTwoPowCoproductToSpec.hasseWeilZeta) *
                q.toPowerSeries := by
              simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
                Polynomial.coe_X]; rw [← hrat]; ring
        _ = (p.comp (Polynomial.X ^ 2) * q).toPowerSeries := by
              rw [hsub, Polynomial.coe_mul]
  have hne0 (r : Polynomial ℚ) (hr0 : r.eval 0 = 1) : r ≠ 0 := fun h ↦ by simp [h] at hr0
  have h1X_ne : (1 - Polynomial.X : Polynomial ℚ) ≠ 0 := hne0 _ (by simp)
  have hq2_ne : q.comp (Polynomial.X ^ 2) ≠ 0 :=
    hne0 _ (by simp [Polynomial.eval_comp, ← Polynomial.coeff_zero_eq_eval_zero, q, hQ0])
  have hp2_ne : p.comp (Polynomial.X ^ 2) ≠ 0 :=
    hne0 _ (by simp [Polynomial.eval_comp, ← Polynomial.coeff_zero_eq_eval_zero, p, hP0])
  have hmult := congrArg (Polynomial.rootMultiplicity 1) hpoly
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hq2_ne h1X_ne) hp_ne),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hq2_ne h1X_ne),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hp2_ne hq_ne),
    rootMultiplicity_one_comp_X_sq q hq_ne, rootMultiplicity_one_comp_X_sq p hp_ne,
    show (1 - Polynomial.X : Polynomial ℚ).rootMultiplicity 1 = 1 from by
      rw [show (1 - Polynomial.X : Polynomial ℚ) =
        Polynomial.C (-1) * (Polynomial.X - Polynomial.C 1) by simp,
        Polynomial.rootMultiplicity_C_mul (by norm_num : (-1 : ℚ) ≠ 0),
        Polynomial.rootMultiplicity_X_sub_C]; simp] at hmult
  omega

private lemma continuous_padicInt_const_of_connected {Y : Type*} [TopologicalSpace Y]
    [ConnectedSpace Y] (ℓ : ℕ) [Fact ℓ.Prime] (g : C(Y, ℤ_[ℓ])) (y₁ y₂ : Y) : g y₁ = g y₂ := by
  by_contra hxy
  have hs : IsPreconnected (Set.range g) := by
    rw [← Set.image_univ]; exact isPreconnected_univ.image g g.continuous.continuousOn
  let r : ℝ := dist (g y₁) (g y₂) / 2
  have hr : 0 < r := half_pos (dist_pos.mpr hxy)
  let U : Set ℤ_[ℓ] := Metric.closedBall (g y₁) r
  have hU_open : IsOpen U := Metric.isOpen_iff.mpr fun z hz ↦ ⟨r, hr, fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢; rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [show w - g y₁ = (w - z) + (z - g y₁) by ring]
    exact (PadicInt.nonarchimedean _ _).trans (max_le hw.le hz)⟩
  obtain ⟨z, _, hzU, hzV⟩ := hs U Uᶜ hU_open Metric.isClosed_closedBall.isOpen_compl
    (fun z _ ↦ em (z ∈ U)) ⟨g y₁, ⟨y₁, rfl⟩, Metric.mem_closedBall_self hr.le⟩
    ⟨g y₂, ⟨y₂, rfl⟩, fun hyU ↦ by
      rw [Metric.mem_closedBall, dist_comm] at hyU; dsimp only [r] at hr hyU; linarith⟩
  exact hzV hzU

private lemma trace_geometricFrobenius_zero_eq_one_of_connected {k : Type u} [Field k] [Finite k]
    {X : Scheme.{u}} (a : X ⟶ Spec (.of k)) [ConnectedSpace (geometricBaseChange a)]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _ (geometricFrobeniusEnd a ℓ 0) = 1 := by
  let K := AlgebraicClosure ℚ_[ℓ]; let Y := geometricBaseChange a
  let e0 : Y.EllAdicCohomology ℓ 0 ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ] :=
    (Scheme.ellAdicCohomologyZeroLinearEquiv Y ℓ).trans
      { toFun := fun g ↦ g (Classical.arbitrary Y), invFun := fun c ↦ ContinuousMap.const Y c
        left_inv := fun g ↦ ContinuousMap.ext fun y ↦
          continuous_padicInt_const_of_connected ℓ g _ y
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let e : Y.EllAdicCohomologyAlgClosed ℓ 0 ≃ₗ[K] K :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) e0).trans
      (TensorProduct.AlgebraTensorModule.rid ℤ_[ℓ] K K)
  have : FiniteDimensional K (Y.EllAdicCohomologyAlgClosed ℓ 0) := e.symm.finiteDimensional
  have hint : (geometricFrobenius a).ellAdicCohomologyPullback ℓ 0 = LinearMap.id := by
    ext x; apply (Scheme.ellAdicCohomologyZeroLinearEquiv Y ℓ).injective
    rw [Scheme.Hom.ellAdicCohomologyZeroLinearEquiv_ellAdicCohomologyPullback, LinearMap.id_apply]
    exact ContinuousMap.ext fun y ↦
      continuous_padicInt_const_of_connected ℓ _ ((geometricFrobenius a) y) y
  have hpull : (geometricFrobenius a).ellAdicCohomologyAlgClosedPullback ℓ 0 = LinearMap.id := by
    rw [Scheme.Hom.ellAdicCohomologyAlgClosedPullback_def, hint]; exact LinearMap.baseChange_id
  rw [geometricFrobeniusEnd_def, hpull, LinearMap.trace_id, e.finrank_eq, Module.finrank_self,
    Nat.cast_one]

private lemma connectedSpace_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) [ConnectedSpace Y] :
    ConnectedSpace X :=
  let h : X ≃ₜ Y := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)
  h.symm.surjective.connectedSpace h.symm.continuous

/-- **Sharpness (under standard Lean axioms) counterexample 1 (`SmoothOfRelativeDimension d`
sharpness — `ℙ¹_k` at
`d = 0`)**: `Tr(F | H^0(ℙ¹_{k̄}, ℚ̄_ℓ)) = 1`, yet `N_1(ℙ¹_k / k) = |k| + 1 ≥ 3`. -/
theorem not_grothendieck_lefschetz_dim_zero_projectiveLine
    (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] :
    ¬ (∀ m : ℕ, 1 ≤ m →
        ((projectiveSpace k 1 ↘ Spec (.of k)).extensionPointCount m : AlgebraicClosure ℚ_[ℓ]) =
          ∑ i : Fin (2 * 0 + 1),
            (-1 : AlgebraicClosure ℚ_[ℓ]) ^ i.1 *
              LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _
                ((geometricFrobeniusEnd (projectiveSpace k 1 ↘ Spec (.of k)) ℓ i.1) ^ m)) := by
  intro htrace
  let e1 := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun k (Fin 2))
  let eBC1 := asIso (geometricBaseChangeMap e1.hom (comp_over e1.hom (Spec (.of k))))
  let eBC2 := (TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection k
    (AlgebraicClosure k)).isoPullback
  have : ConnectedSpace (geometricBaseChange (projectiveSpace k 1 ↘ Spec (.of k))) :=
    connectedSpace_of_iso (eBC2 ≪≫ eBC1).symm
  have h1 := htrace 1 le_rfl
  rw [Fin.sum_univ_one] at h1; simp only [Fin.val_zero, pow_zero, one_mul, pow_one] at h1
  rw [trace_geometricFrobenius_zero_eq_one_of_connected, Scheme.Hom.extensionPointCount_one,
    numberOfRationalPoints_projectiveSpace] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.cast_add, Nat.cast_one] at h1
  exact (Nat.cast_ne_zero.mpr (Nat.card_pos (α := k)).ne') (by linear_combination h1)

/-- **Sharpness (under standard Lean axioms) counterexample 2 (`IsProper` / dimension sharpness —
`𝔸¹_k` at `d = 0`)**:
`Tr(F | H^0(𝔸¹_{k̄}, ℚ̄_ℓ)) = 1`, yet `N_1(𝔸¹_k / k) = |k| ≥ 2`. -/
theorem not_grothendieck_lefschetz_dim_zero_affineLine
    (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] :
    ¬ (∀ m : ℕ, 1 ≤ m →
        ((𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)).extensionPointCount m :
            AlgebraicClosure ℚ_[ℓ]) =
          ∑ i : Fin (2 * 0 + 1),
            (-1 : AlgebraicClosure ℚ_[ℓ]) ^ i.1 *
              LinearMap.trace (AlgebraicClosure ℚ_[ℓ]) _
                ((geometricFrobeniusEnd
                  (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)) ℓ i.1) ^ m)) := by
  intro htrace
  let eBC := (AffineSpace.isPullback_map (n := ULift.{u} (Fin 1))
    (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).isoPullback
  have : ConnectedSpace (geometricBaseChange (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k))) :=
    connectedSpace_of_iso eBC.symm
  have h1 := htrace 1 le_rfl
  rw [Fin.sum_univ_one] at h1; simp only [Fin.val_zero, pow_zero, one_mul, pow_one] at h1
  rw [trace_geometricFrobenius_zero_eq_one_of_connected,
    Scheme.Hom.extensionPointCount_affineSpace 1 one_ne_zero, one_mul, pow_one] at h1
  exact (Finite.one_lt_card (α := k)).ne' (by exact_mod_cast h1)

end AlgebraicGeometry
