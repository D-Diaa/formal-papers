module

public import PaperLib.AlgebraicGeometry.AbelianVariety.HondaTate
public import PaperLib.NumberTheory.EllipticCurve.FaltingsMordell.TateIsogeny

import PaperLib.RingTheory.AlgebraTower.GenerationRank
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Galois Characterization of Isogeny Classes and `ℓ`-Independence via Faltings's Theorem

This module derives the rational Tate-isogeny theorem, general Galois characterization of
`K`-isogeny classes, and `ℓ`-independence corollaries from `faltings_tate_hom_bijective` (a
corollary of the registered megatheorem `faltings_tate`) on canonical `AbelianVariety`,
`IsogenyCategory`, and `TauCeti.TateModule` carriers.

First, under standard Lean axioms, we prove finiteness and freeness of `TauCeti.TateModule p M`
whenever `M[p]`
is finite, specialize to `T_ℓ(A, L)` and `V_ℓ(A, L)` for an abelian variety `A` over `K` and a
field extension `L / K` with `(ℓ : L) ≠ 0`, and construct `ratHomToRationalTateIntertwiningMap`.
Second, marking every dependent declaration `@[megatheorem_corollary]`, we deduce over any number
field `K`: bijectivity of `ℚ_[ℓ] ⊗[ℚ] RatHom A B → Hom_{Gal(K̄/K)}(V_ℓ(A, K̄), V_ℓ(B, K̄))`,
`FiniteDimensional ℚ (RatHom A B)`, `AreIsogenous A B ↔ Nonempty (V_ℓ(A, K̄) ≃ V_ℓ(B, K̄))` for
arbitrary `A, B`, and `ℓ`-independence of intertwiner dimensions and representation equivalence.
Finally, we provide witnesses under standard Lean axioms on `E : y² = x³ - x` over `ℚ` and
`trivial K`.

## Main declarations

* standard Lean axioms Tate-module finiteness/freeness, rational Hom map, and Tate-bijection
  transfers:
  `TauCeti.TateModule.finite_level_of_finite_torsionBy`,
  `TauCeti.TateModule.finite_of_finite_torsionBy`, `TauCeti.TateModule.isTorsionFree`,
  `TauCeti.TateModule.free_of_finite_torsionBy`, `finite_torsionBy_pointGroup`,
  `finite_pointTateModule`, `free_pointTateModule`, `finiteDimensional_rationalTateModule`,
  `baseChangeIntertwiningMap`, `ratHomToRationalTateIntertwiningMap`,
  `bijective_ratHomToRationalTateIntertwiningMap_of_tateHom_bijective`,
  `ratHomRationalTateLinearEquivOfBijective`, `finiteDimensional_ratHom_of_tateHom_bijective`,
  `finrank_rationalTateIntertwiningMap_eq_finrank_ratHom_of_tateHom_bijective`,
  `areIsogenous_iff_nonempty_isogenyCategory_iso`, `AreIsogenous.symm_of_charZero`.
* `@[megatheorem_corollary]` Galois isogeny and `ℓ`-independence consequences:
  `faltings_ratHom_tate_consequences`, `areIsogenous_iff_nonempty_rationalGaloisTateEquiv`,
  `faltings_tate_ell_independence`.
* Witnesses (under standard Lean axioms): `exists_rat_elliptic_finite_free_tateModule`,
  `subsingleton_pointTateModule_trivial`, `finrank_rationalTateModule_trivial`,
  `ratHomToRationalTateIntertwiningMap_bijective_trivial_left`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TensorProduct Representation TauCeti.AlgebraicGeometry
open scoped MonObj

/-! ### Section 1 (under standard Lean axioms): Finiteness, torsion-freeness, and freeness of
`TauCeti.TateModule` -/

namespace TauCeti.TateModule

noncomputable section

private lemma subsingleton_level_zero {p : ℕ} {M : Type*} [AddCommGroup M] :
    Subsingleton (TateModuleLevel p M 0) :=
  ⟨fun x y ↦ Subtype.ext <| by
    have hx : (x : M) = 0 := by simpa using AddSubgroup.torsionBy.nsmul_iff.mp x.2
    have hy : (y : M) = 0 := by simpa using AddSubgroup.torsionBy.nsmul_iff.mp y.2
    exact hx.trans hy.symm⟩

/-- If `M[p]` is finite, then every prime-power torsion level `M[p^n]` is finite. -/
theorem finite_level_of_finite_torsionBy {p : ℕ} {M : Type*} [AddCommGroup M]
    (hfin : Finite (AddSubgroup.torsionBy M (p : ℤ))) (n : ℕ) :
    Finite (TateModuleLevel p M n) := by
  induction n with
  | zero => have := subsingleton_level_zero (p := p) (M := M); exact Finite.of_subsingleton
  | succ n ih =>
    let f := tateModuleTransition p M n
    have hker : Finite f.ker := Finite.of_injective
      (fun x : f.ker ↦ (⟨((x.1 : TateModuleLevel p M (n + 1)) : M), by
        change (p : ℤ) • ((x.1 : TateModuleLevel p M (n + 1)) : M) = 0
        rw [natCast_zsmul]; simpa [f] using congrArg Subtype.val x.2⟩ :
        AddSubgroup.torsionBy M (p : ℤ)))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)))
    have hfib : ∀ y, Finite {x : TateModuleLevel p M (n + 1) // f x = y} := fun y ↦ by
      by_cases hne : Nonempty {x : TateModuleLevel p M (n + 1) // f x = y}
      · obtain ⟨⟨x₀, hx₀⟩⟩ := hne
        exact Finite.of_injective
          (fun x : {x // f x = y} ↦
            (⟨x.1 - x₀, by rw [AddMonoidHom.mem_ker, map_sub, x.2, hx₀, sub_self]⟩ : f.ker))
          (fun _ _ h ↦ Subtype.ext (sub_left_injective (congrArg Subtype.val h)))
      · have : IsEmpty {x : TateModuleLevel p M (n + 1) // f x = y} := not_nonempty_iff.mp hne
        infer_instance
    exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv f)

/-- If `M[p]` is finite for a prime `p`, `TateModule p M` is finitely generated over `ℤ_[p]`. -/
theorem finite_of_finite_torsionBy {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    (hfin : Finite (AddSubgroup.torsionBy M (p : ℤ))) :
    Module.Finite ℤ_[p] (TateModule p M) := by
  have : ∀ n, Finite (TateModuleLevel p M n) := finite_level_of_finite_torsionBy hfin
  have : Finite (proj (p := p) (A := M) 1).range := Subtype.finite
  obtain ⟨r, ⟨eRange⟩⟩ := Finite.exists_equiv_fin (proj (p := p) (A := M) 1).range
  choose e he using fun i : Fin r ↦ (eRange.symm i).2
  let L : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] TateModule p M := Fintype.linearCombination ℤ_[p] e
  have hcont : Continuous L := by
    have hsum : ∀ s : Finset (Fin r), Continuous fun c : Fin r → ℤ_[p] ↦ ∑ i ∈ s, c i • e i :=
      fun s ↦ Finset.induction_on s (by simpa using continuous_const) fun a t hat ih ↦ by
        simp_rw [Finset.sum_insert hat]; exact ((continuous_apply a).smul continuous_const).add ih
    have hfun : (L : (Fin r → ℤ_[p]) → TateModule p M) = fun c ↦ ∑ i ∈ Finset.univ, c i • e i :=
      funext fun c ↦ Fintype.linearCombination_apply ℤ_[p] e c
    rw [hfun]; exact hsum Finset.univ
  have hlevel : ∀ n (y : TateModule p M), ∃ c : Fin r → ℤ_[p], proj n (L c) = proj n y := by
    intro n; induction n with
    | zero =>
      intro _; have := subsingleton_level_zero (p := p) (M := M); exact ⟨0, Subsingleton.elim _ _⟩
    | succ n ih =>
      intro y; let i : Fin r := eRange ⟨proj 1 y, ⟨y, rfl⟩⟩
      have hi : proj 1 (e i) = proj 1 y := (he i).trans (by simp [i])
      obtain ⟨y', hy'⟩ := (proj_eq_zero_iff (n := 1) (x := y - e i)).mp <| by
        rw [map_sub, hi, sub_self]
      obtain ⟨c', hc'⟩ := ih y'
      obtain ⟨z, hz⟩ := (proj_eq_zero_iff (n := n) (x := y' - L c')).mp <| by
        rw [map_sub, hc', sub_self]
      let c : Fin r → ℤ_[p] := Pi.single i (1 : ℤ_[p]) + (p : ℤ_[p]) • c'
      have hLc : L c = e i + (p : ℤ_[p]) • L c' := by
        rw [map_add, map_smul, Fintype.linearCombination_apply]; simp
      have h0 : proj (n + 1) (y - L c) = 0 := proj_eq_zero_iff.mpr ⟨z, by
        rw [pow_one] at hy'
        rw [hLc, sub_add_eq_sub_sub, hy', Nat.cast_smul_eq_nsmul, ← smul_sub, hz, ← mul_nsmul',
          ← pow_succ']⟩
      exact ⟨c, (sub_eq_zero.mp (by rwa [map_sub] at h0)).symm⟩
  exact Module.Finite.of_surjective L fun y ↦ by
    set t : ℕ → Set (Fin r → ℤ_[p]) := fun n ↦ {c | proj n (L c) = proj n y}
    have hsub {m n : ℕ} (hmn : m ≤ n) : t n ⊆ t m := fun c (hc : proj n (L c) = proj n y) ↦
      Subtype.ext <| by rw [coe_proj_eq_pow_sub_nsmul _ hmn, coe_proj_eq_pow_sub_nsmul y hmn, hc]
    obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
      (fun m n ↦ ⟨max m n, hsub (le_max_left _ _), hsub (le_max_right _ _)⟩) (fun n ↦ hlevel n y)
      (fun n ↦ ((continuous_iff.1 hcont n).isClosed_fiber _).isCompact)
      (fun n ↦ (continuous_iff.1 hcont n).isClosed_fiber _)
    exact ⟨c, ext fun n ↦ Set.mem_iInter.1 hc n⟩

private lemma inv_unitCoeff_mul_self {p : ℕ} [Fact p.Prime] {c : ℤ_[p]} (hc0 : c ≠ 0) :
    (↑(PadicInt.unitCoeff hc0)⁻¹ : ℤ_[p]) * c = (p : ℤ_[p]) ^ c.valuation :=
  (congrArg ((↑(PadicInt.unitCoeff hc0)⁻¹ : ℤ_[p]) * ·) (PadicInt.unitCoeff_spec hc0)).trans <| by
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- For every prime `p` and commutative group `M`, `TateModule p M` is `ℤ_[p]`-torsion-free. -/
theorem isTorsionFree (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M] :
    Module.IsTorsionFree ℤ_[p] (TateModule p M) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]; intro a x hax
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hpow : ((p : ℤ_[p]) ^ a.valuation) • x = 0 := by
      have hu := congrArg ((↑(PadicInt.unitCoeff ha)⁻¹ : ℤ_[p]) • ·) hax
      rwa [smul_zero, smul_smul, inv_unitCoeff_mul_self ha] at hu
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hpow; exact eq_zero_of_pow_nsmul_eq_zero hpow

/-- If `M[p]` is finite for a prime `p`, then `TateModule p M` is free over `ℤ_[p]`. -/
theorem free_of_finite_torsionBy {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    (hfin : Finite (AddSubgroup.torsionBy M (p : ℤ))) : Module.Free ℤ_[p] (TateModule p M) := by
  have := finite_of_finite_torsionBy hfin; have := isTorsionFree p M
  exact Module.free_of_finite_type_torsion_free'

end

end TauCeti.TateModule

/-! ### Section 2 (under standard Lean axioms): Abelian-variety Tate finiteness and rational Tate
homomorphism map -/

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open PaperLib.AlgebraicGeometry.AbelianVariety
open scoped Hom

universe u

noncomputable section

section StandardAxiomsAbelianTate

variable {K : Type u} [Field K]

private lemma finite_over_hom_of_isFinite {X : Over (Spec (.of K))} [IsFinite X.hom]
    (L : Type u) [Field L] [Algebra K L] : Finite (specOver K L ⟶ X) := by
  have : IsAffine X.left := isAffine_of_isAffineHom X.hom
  let φ : CommRingCat.of K ⟶ Γ(X.left, ⊤) := (Scheme.ΓSpecIso (.of K)).inv ≫ X.hom.appTop
  have hSpec_eq : Spec.map φ = X.left.isoSpec.inv ≫ X.hom := by
    rw [Spec.map_comp, ← Scheme.isoSpec_inv_naturality X.hom, Scheme.isoSpec_Spec_inv]
  have hfin_φ : φ.hom.Finite := by rw [← IsFinite.SpecMap_iff, hSpec_eq]; infer_instance
  algebraize [φ.hom]; have : Module.Finite K Γ(X.left, ⊤) := inferInstance
  let toAlg : (specOver K L ⟶ X) → (Γ(X.left, ⊤) →ₐ[K] L) := fun y ↦
    { toRingHom := (y.left.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom
      commutes' := fun a ↦ by
        have hw : X.hom.appTop ≫ y.left.appTop =
            (Spec.map (CommRingCat.ofHom (algebraMap K L))).appTop := by
          rw [← Scheme.Hom.comp_appTop, Over.w y]; rfl
        have h1 : φ ≫ y.left.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom =
            CommRingCat.ofHom (algebraMap K L) := by
          dsimp only [φ]
          rw [Category.assoc, ← Category.assoc X.hom.appTop, hw, ← Category.assoc,
            ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact congrArg (fun g : CommRingCat.of K ⟶ CommRingCat.of L ↦ g.hom a) h1 }
  exact Finite.of_injective toAlg fun y₁ y₂ hy ↦ by
    ext1; apply ext_of_isAffine; rw [← cancel_mono (Scheme.ΓSpecIso (.of L)).hom]
    exact CommRingCat.hom_ext (RingHom.ext fun r ↦ congrArg (fun f ↦ f r) hy)

private lemma toPoint_zsmul {A : AbelianVariety K} {Z : Over (Spec (.of K))} (n : ℤ)
    (x : PointGroup A Z) : PointGroup.toPoint (n • x) = PointGroup.toPoint x ^ n := by
  let φ : PointGroup A Z →+ Additive (Z ⟶ A.toOver) :=
    { toFun := fun p ↦ Additive.ofMul (PointGroup.toPoint p)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  simpa [φ, toMul_zsmul] using congrArg Additive.toMul (map_zsmul φ n x)

/-- If `(ℓ : L) ≠ 0`, the `ℓ`-torsion subgroup `A(L)[ℓ]` is finite. -/
theorem finite_torsionBy_pointGroup (ℓ : ℕ) (A : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] (hℓ : (ℓ : L) ≠ 0) :
    Finite (AddSubgroup.torsionBy (PointGroup A (specOver K L)) (ℓ : ℤ)) := by
  have hℓK : ((ℓ : ℤ) : K) ≠ 0 := fun h0 ↦ hℓ <| by
    simpa [Int.cast_natCast] using congrArg (algebraMap K L) h0
  have hiso := isIsogeny_mulBy_of_ne_zero A hℓK
  have : IsFinite (torsion A (ℓ : ℤ)).X.hom := by
    rw [torsion_eq_ker_mulBy]
    exact ((isIsogeny_iff_isFinite_ker_and_dim_eq (mulBy A (ℓ : ℤ))).mp hiso).1
  have := finite_over_hom_of_isFinite (X := (torsion A (ℓ : ℤ)).X) L
  have : Finite (zpowGroupHom (ℓ : ℤ) :
      (specOver K L ⟶ A.toOver) →* (specOver K L ⟶ A.toOver)).ker :=
    Finite.of_equiv _ (torsionPointsMulEquiv A (ℓ : ℤ) (specOver K L)).toEquiv
  refine Finite.of_injective
    (fun x : AddSubgroup.torsionBy (PointGroup A (specOver K L)) (ℓ : ℤ) ↦
      (⟨PointGroup.toPoint x.1, by
        rw [MonoidHom.mem_ker, zpowGroupHom_apply, ← toPoint_zsmul,
          show (ℓ : ℤ) • x.1 = 0 from x.2, PointGroup.toPoint_zero]⟩ :
        (zpowGroupHom (ℓ : ℤ) : (specOver K L ⟶ A.toOver) →* (specOver K L ⟶ A.toOver)).ker))
    (fun _ _ h ↦ Subtype.ext (PointGroup.ext (congrArg Subtype.val h)))

/-- If `(ℓ : L) ≠ 0`, the integral Tate module `T_ℓ(A, L)` is finitely generated over `ℤ_[ℓ]`. -/
theorem finite_pointTateModule (ℓ : ℕ) [Fact ℓ.Prime] (A : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] (hℓ : (ℓ : L) ≠ 0) :
    Module.Finite ℤ_[ℓ] (pointTateModule ℓ A (specOver K L)) :=
  TauCeti.TateModule.finite_of_finite_torsionBy (finite_torsionBy_pointGroup ℓ A L hℓ)

/-- If `(ℓ : L) ≠ 0`, the integral Tate module `T_ℓ(A, L)` is free over `ℤ_[ℓ]`. -/
theorem free_pointTateModule (ℓ : ℕ) [Fact ℓ.Prime] (A : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] (hℓ : (ℓ : L) ≠ 0) :
    Module.Free ℤ_[ℓ] (pointTateModule ℓ A (specOver K L)) :=
  TauCeti.TateModule.free_of_finite_torsionBy (finite_torsionBy_pointGroup ℓ A L hℓ)

/-- If `(ℓ : L) ≠ 0`, the rational Tate module `V_ℓ(A, L)` is finite-dimensional over `ℚ_[ℓ]`. -/
theorem finiteDimensional_rationalTateModule (ℓ : ℕ) [Fact ℓ.Prime] (A : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] (hℓ : (ℓ : L) ≠ 0) :
    FiniteDimensional ℚ_[ℓ] (rationalTateModule ℓ A L) := by
  have := finite_pointTateModule ℓ A L hℓ; infer_instance

private lemma injective_mk_rationalTateModule (ℓ : ℕ) [Fact ℓ.Prime] (A : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] :
    Function.Injective (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (pointTateModule ℓ A (specOver K L)) 1) := by
  let mkMap := TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (pointTateModule ℓ A (specOver K L)) 1
  have : IsLocalizedModule (nonZeroDivisors ℤ_[ℓ]) mkMap :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ_[ℓ]) ℚ_[ℓ]
  have htf := TauCeti.TateModule.isTorsionFree ℓ (PointGroup A (specOver K L))
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors ℤ_[ℓ]) mkMap).mp
    (by simpa [mkMap] using LinearMap.mem_ker.mp hx : mkMap x = mkMap 0)
  rw [smul_zero, Submonoid.smul_def] at hc
  exact ((Module.isTorsionFree_iff_smul_eq_zero.mp htf) (c : ℤ_[ℓ]) x hc).resolve_left
    (mem_nonZeroDivisors_iff_ne_zero.mp c.2)

private lemma exists_pow_smul_eq_tmul_rationalTateModule (ℓ : ℕ) [Fact ℓ.Prime]
    {A : AbelianVariety K} {L : Type u} [Field L] [Algebra K L] (v : rationalTateModule ℓ A L) :
    ∃ (k : ℕ) (x : pointTateModule ℓ A (specOver K L)),
      ((ℓ : ℚ_[ℓ]) ^ k) • v = (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] x := by
  let mkMap := TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (pointTateModule ℓ A (specOver K L)) 1
  have : IsLocalizedModule (nonZeroDivisors ℤ_[ℓ]) mkMap :=
    IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ_[ℓ]) ℚ_[ℓ]
  obtain ⟨⟨y, c⟩, hy⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ_[ℓ]) mkMap v
  have hc0 : (c : ℤ_[ℓ]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
  have hu : (↑(PadicInt.unitCoeff hc0)⁻¹ : ℤ_[ℓ]) * (c : ℤ_[ℓ]) =
      (ℓ : ℤ_[ℓ]) ^ (c : ℤ_[ℓ]).valuation :=
    (congrArg ((↑(PadicInt.unitCoeff hc0)⁻¹ : ℤ_[ℓ]) * ·) (PadicInt.unitCoeff_spec hc0)).trans <| by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  refine ⟨(c : ℤ_[ℓ]).valuation, (↑(PadicInt.unitCoeff hc0)⁻¹ : ℤ_[ℓ]) • y, ?_⟩
  have hy' := congrArg ((↑(PadicInt.unitCoeff hc0)⁻¹ : ℤ_[ℓ]) • ·) hy
  rw [Submonoid.smul_def, smul_smul, hu] at hy'
  rw [show ((ℓ : ℚ_[ℓ]) ^ (c : ℤ_[ℓ]).valuation) =
    algebraMap ℤ_[ℓ] ℚ_[ℓ] ((ℓ : ℤ_[ℓ]) ^ (c : ℤ_[ℓ]).valuation) by simp, algebraMap_smul]
  exact hy'.trans (mkMap.map_smul _ y).symm

private lemma exists_lattice_intertwiningMap (ℓ : ℕ) [Fact ℓ.Prime]
    {A B : AbelianVariety K} {L : Type u} [Field L] [Algebra K L]
    [Module.Finite ℤ_[ℓ] (pointTateModule ℓ A (specOver K L))]
    (ψ : (rationalGaloisTateRepresentation ℓ A L).IntertwiningMap
      (rationalGaloisTateRepresentation ℓ B L)) :
    ∃ (k : ℕ) (ψ₀ : (galoisTateRepresentation ℓ A L).IntertwiningMap
        (galoisTateRepresentation ℓ B L)),
      ∀ x : pointTateModule ℓ A (specOver K L),
        ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] ψ₀ x) = ((ℓ : ℚ_[ℓ]) ^ k) • ψ ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] x) := by
  classical
  let ιA := TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (pointTateModule ℓ A (specOver K L)) 1
  let ιB := TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] (pointTateModule ℓ B (specOver K L)) 1
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ_[ℓ]) (M := pointTateModule ℓ A (specOver K L))
  choose k y hky using fun x : pointTateModule ℓ A (specOver K L) ↦
    exists_pow_smul_eq_tmul_rationalTateModule ℓ (ψ (ιA x))
  let N₀ := s.sup k
  let F : pointTateModule ℓ A (specOver K L) →ₗ[ℤ_[ℓ]] rationalTateModule ℓ B L :=
    ((((ℓ : ℚ_[ℓ]) ^ N₀) • ψ.toLinearMap).restrictScalars ℤ_[ℓ]).comp ιA
  have hmem : ∀ x, F x ∈ LinearMap.range ιB := by
    suffices htop : Submodule.comap F (LinearMap.range ιB) = ⊤ from
      fun x ↦ Submodule.mem_comap.mp (htop ▸ Submodule.mem_top)
    rw [← top_le_iff, ← hs, Submodule.span_le]; intro x hx
    refine ⟨((ℓ : ℤ_[ℓ]) ^ (N₀ - k x)) • y x, ?_⟩
    rw [map_smul, ← algebraMap_smul ℚ_[ℓ], map_pow, map_natCast]
    change ((ℓ : ℚ_[ℓ]) ^ (N₀ - k x)) • ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] y x) = F x
    rw [← hky x, smul_smul, ← pow_add, Nat.sub_add_cancel (Finset.le_sup hx)]; rfl
  let e := LinearEquiv.ofInjective ιB (injective_mk_rationalTateModule ℓ B L)
  let ψ₀ := e.symm.toLinearMap.comp (F.codRestrict (LinearMap.range ιB) hmem)
  have hψ₀ : ∀ x, ιB (ψ₀ x) = ((ℓ : ℚ_[ℓ]) ^ N₀) • ψ (ιA x) := fun x ↦ by simp [ψ₀, e, F]
  have hint : ∀ σ : L ≃ₐ[K] L,
      ψ₀ ∘ₗ galoisTateRepresentation ℓ A L σ = galoisTateRepresentation ℓ B L σ ∘ₗ ψ₀ :=
    fun σ ↦ LinearMap.ext fun x ↦ injective_mk_rationalTateModule ℓ B L <| by
      change ιB (ψ₀ (galoisTateRepresentation ℓ A L σ x)) =
        ιB (galoisTateRepresentation ℓ B L σ (ψ₀ x))
      rw [hψ₀]
      change ((ℓ : ℚ_[ℓ]) ^ N₀) • ψ ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] galoisTateRepresentation ℓ A L σ x) =
        (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] galoisTateRepresentation ℓ B L σ (ψ₀ x)
      rw [← rationalGaloisTateRepresentation_apply_tmul ℓ A L σ 1 x,
        ← rationalGaloisTateRepresentation_apply_tmul ℓ B L σ 1 (ψ₀ x),
        show (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] ψ₀ x = ((ℓ : ℚ_[ℓ]) ^ N₀) • ψ (ιA x) from hψ₀ x, map_smul]
      exact congrArg (((ℓ : ℚ_[ℓ]) ^ N₀) • ·) (congrArg (· (ιA x)) (ψ.isIntertwining' σ))
  exact ⟨N₀, ⟨ψ₀, hint⟩, hψ₀⟩

/-- `rationalTateIntertwiningMap` sends the zero morphism `1 : A ⟶ B` to `0`. -/
@[simp]
theorem rationalTateIntertwiningMap_one (ℓ : ℕ) [Fact ℓ.Prime] (A B : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] : rationalTateIntertwiningMap ℓ L (1 : A ⟶ B) = 0 :=
  IntertwiningMap.ext <| by
    rw [rationalTateIntertwiningMap_def, pointTateModuleMap_one, LinearMap.baseChange_zero]; rfl

/-- `rationalTateIntertwiningMap` sends `f * g` to the sum of the induced intertwiners. -/
@[simp]
theorem rationalTateIntertwiningMap_mul (ℓ : ℕ) [Fact ℓ.Prime] {A B : AbelianVariety K}
    (L : Type u) [Field L] [Algebra K L] (f g : A ⟶ B) :
    rationalTateIntertwiningMap ℓ L (f * g) =
      rationalTateIntertwiningMap ℓ L f + rationalTateIntertwiningMap ℓ L g :=
  IntertwiningMap.ext <| by
    change (rationalTateIntertwiningMap ℓ L (f * g)).toLinearMap =
      (rationalTateIntertwiningMap ℓ L f).toLinearMap +
        (rationalTateIntertwiningMap ℓ L g).toLinearMap
    rw [rationalTateIntertwiningMap_def, rationalTateIntertwiningMap_def,
      rationalTateIntertwiningMap_def, pointTateModuleMap_mul, LinearMap.baseChange_add]

/-- Canonical `ℚ_[ℓ]`-linear base-change map from `ℚ_[ℓ] ⊗_{ℤ_[ℓ]} Hom_{Gal}(T_ℓ A, T_ℓ B)` to
`Hom_{Gal}(V_ℓ A, V_ℓ B)`. -/
def baseChangeIntertwiningMap (ℓ : ℕ) [Fact ℓ.Prime] (A B : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] :
    (ℚ_[ℓ] ⊗[ℤ_[ℓ]] ((galoisTateRepresentation ℓ A L).IntertwiningMap
        (galoisTateRepresentation ℓ B L))) →ₗ[ℚ_[ℓ]]
      (rationalGaloisTateRepresentation ℓ A L).IntertwiningMap
        (rationalGaloisTateRepresentation ℓ B L) :=
  let : Module ℤ_[ℓ] ((rationalGaloisTateRepresentation ℓ A L).IntertwiningMap
      (rationalGaloisTateRepresentation ℓ B L)) := Module.compHom _ (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  let : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] ((rationalGaloisTateRepresentation ℓ A L).IntertwiningMap
      (rationalGaloisTateRepresentation ℓ B L)) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let one : (galoisTateRepresentation ℓ A L).IntertwiningMap (galoisTateRepresentation ℓ B L)
      →ₗ[ℤ_[ℓ]] (rationalGaloisTateRepresentation ℓ A L).IntertwiningMap
        (rationalGaloisTateRepresentation ℓ B L) :=
    { toFun := fun φ ↦
        { toLinearMap := LinearMap.baseChange ℚ_[ℓ] φ.toLinearMap
          isIntertwining' := fun σ ↦ by
            rw [rationalGaloisTateRepresentation_def, rationalGaloisTateRepresentation_def,
              ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, φ.isIntertwining' σ] }
      map_add' := fun φ ψ ↦
        IntertwiningMap.ext (LinearMap.baseChange_add φ.toLinearMap ψ.toLinearMap)
      map_smul' := fun c φ ↦ IntertwiningMap.ext <| LinearMap.ext fun v ↦
        TensorProduct.inductionOn v
          (fun a x ↦ by
            change a ⊗ₜ[ℤ_[ℓ]] (c • φ x) = (algebraMap ℤ_[ℓ] ℚ_[ℓ] c) • (a ⊗ₜ[ℤ_[ℓ]] φ x)
            rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul])
          (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy]) }
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c ↦ c • one
      map_add' := fun c₁ c₂ ↦ LinearMap.ext fun _ ↦ add_smul c₁ c₂ _
      map_smul' := fun c₁ c₂ ↦ LinearMap.ext fun _ ↦ mul_smul c₁ c₂ _ }

/-- Value of `baseChangeIntertwiningMap` on a pure tensor `c ⊗ₜ φ`. -/
@[simp, grind =]
theorem baseChangeIntertwiningMap_tmul (ℓ : ℕ) [Fact ℓ.Prime] (A B : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] (c : ℚ_[ℓ])
    (φ : (galoisTateRepresentation ℓ A L).IntertwiningMap (galoisTateRepresentation ℓ B L)) :
    (baseChangeIntertwiningMap ℓ A B L (c ⊗ₜ[ℤ_[ℓ]] φ)).toLinearMap =
      c • LinearMap.baseChange ℚ_[ℓ] φ.toLinearMap := by rfl

/-- Whenever `(ℓ : L) ≠ 0`, `baseChangeIntertwiningMap` is a `ℚ_[ℓ]`-linear bijection. -/
theorem baseChangeIntertwiningMap_bijective (ℓ : ℕ) [Fact ℓ.Prime] (A B : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] (hℓ : (ℓ : L) ≠ 0) :
    Function.Bijective (baseChangeIntertwiningMap ℓ A B L) := by
  have := finite_pointTateModule ℓ A L hℓ; constructor
  · rw [injective_iff_map_eq_zero]; intro z hz
    let M := (galoisTateRepresentation ℓ A L).IntertwiningMap (galoisTateRepresentation ℓ B L)
    let mkM := TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] M 1
    have : IsLocalizedModule (nonZeroDivisors ℤ_[ℓ]) mkM :=
      IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ_[ℓ]) ℚ_[ℓ]
    obtain ⟨⟨φ, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ_[ℓ]) mkM z
    have hφ0 : baseChangeIntertwiningMap ℓ A B L (mkM φ) = 0 := by
      rw [← hs, Submonoid.smul_def, ← algebraMap_smul ℚ_[ℓ], map_smul, hz, smul_zero]
    have hφ : φ = 0 := IntertwiningMap.ext <| LinearMap.ext fun x ↦
      injective_mk_rationalTateModule ℓ B L <| by
        have hv := congrArg (fun f ↦ f.toLinearMap ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] x)) hφ0
        change (baseChangeIntertwiningMap ℓ A B L ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] φ)).toLinearMap
          ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] x) = 0 at hv
        rw [baseChangeIntertwiningMap_tmul, one_smul, LinearMap.baseChange_tmul] at hv
        simpa [TensorProduct.tmul_zero] using hv
    have hsz : (algebraMap ℤ_[ℓ] ℚ_[ℓ] (s : ℤ_[ℓ])) • z = 0 := by
      rw [algebraMap_smul, ← Submonoid.smul_def, hs, hφ, map_zero]
    exact (smul_eq_zero.mp hsz).resolve_left
      (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ]) s.2)
  · intro ψ
    obtain ⟨k, ψ₀, hψ₀⟩ := exists_lattice_intertwiningMap ℓ ψ
    have hpow : ((ℓ : ℚ_[ℓ]) ^ k) ≠ 0 :=
      pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
    refine ⟨(((ℓ : ℚ_[ℓ]) ^ k)⁻¹) ⊗ₜ[ℤ_[ℓ]] ψ₀, IntertwiningMap.ext <| LinearMap.ext fun v ↦
      TensorProduct.inductionOn v (fun c x ↦ ?_) (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])⟩
    have h1 : (baseChangeIntertwiningMap ℓ A B L (((ℓ : ℚ_[ℓ]) ^ k)⁻¹ ⊗ₜ[ℤ_[ℓ]] ψ₀)).toLinearMap
        (c ⊗ₜ[ℤ_[ℓ]] x) = ((ℓ : ℚ_[ℓ]) ^ k)⁻¹ • (c • ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] ψ₀ x)) := by
      rw [baseChangeIntertwiningMap_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one]; rfl
    rw [h1, hψ₀ x, smul_comm c ((ℓ : ℚ_[ℓ]) ^ k), smul_smul, inv_mul_cancel₀ hpow, one_smul,
      ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl

/-- Canonical `ℚ_[ℓ]`-linear comparison map
`ℚ_[ℓ] ⊗[ℚ] RatHom A B →ₗ[ℚ_[ℓ]] Hom_{Gal(L/K)}(V_ℓ(A, L), V_ℓ(B, L))`. -/
def ratHomToRationalTateIntertwiningMap (ℓ : ℕ) [Fact ℓ.Prime]
    (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (ℚ_[ℓ] ⊗[ℚ] RatHom A B) →ₗ[ℚ_[ℓ]]
      (rationalGaloisTateRepresentation ℓ A L).IntertwiningMap
        (rationalGaloisTateRepresentation ℓ B L) :=
  (baseChangeIntertwiningMap ℓ A B L).comp <|
    (LinearMap.baseChange ℚ_[ℓ] (tateHomMap ℓ A B L)).comp <|
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] _).symm.toLinearMap
        |>.comp (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℚ_[ℓ] ℚ_[ℓ] _).toLinearMap

/-- Factorization of `ratHomToRationalTateIntertwiningMap` via `tateHomMap`. -/
theorem ratHomToRationalTateIntertwiningMap_def (ℓ : ℕ) [Fact ℓ.Prime]
    (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    ratHomToRationalTateIntertwiningMap ℓ A B L =
      (baseChangeIntertwiningMap ℓ A B L).comp
        ((LinearMap.baseChange ℚ_[ℓ] (tateHomMap ℓ A B L)).comp
          ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ]
              (Additive (A ⟶ B))).symm.toLinearMap.comp
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℚ_[ℓ] ℚ_[ℓ]
              (Additive (A ⟶ B))).toLinearMap)) := by rfl

/-- Value of `ratHomToRationalTateIntertwiningMap` on a pure tensor `c ⊗ₜ (q ⊗ₜ f)`. -/
@[simp, grind =]
theorem ratHomToRationalTateIntertwiningMap_tmul (ℓ : ℕ) [Fact ℓ.Prime] (A B : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] (c : ℚ_[ℓ]) (q : ℚ) (f : A ⟶ B) :
    ratHomToRationalTateIntertwiningMap ℓ A B L (c ⊗ₜ[ℚ] (q ⊗ₜ[ℤ] Additive.ofMul f)) =
      (c * algebraMap ℚ ℚ_[ℓ] q) • rationalTateIntertwiningMap ℓ L f := by
  apply IntertwiningMap.ext; rw [ratHomToRationalTateIntertwiningMap_def]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    LinearMap.baseChange_tmul, tateHomMap_one_tmul, baseChangeIntertwiningMap_tmul,
    IntertwiningMap.toLinearMap_smul, tateIntertwiningMap_def, rationalTateIntertwiningMap_def,
    Algebra.smul_def, mul_comm (algebraMap ℚ ℚ_[ℓ] q) c]

/-- `ratHomToRationalTateIntertwiningMap` sends `1 ⊗ₜ toRatHom f` to `V_ℓ(f)`. -/
@[simp, grind =]
theorem ratHomToRationalTateIntertwiningMap_one_tmul_toRatHom (ℓ : ℕ) [Fact ℓ.Prime]
    {A B : AbelianVariety K} (L : Type u) [Field L] [Algebra K L] (f : A ⟶ B) :
    ratHomToRationalTateIntertwiningMap ℓ A B L ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] toRatHom f) =
      rationalTateIntertwiningMap ℓ L f := by
  rw [toRatHom_def, ratHomToRationalTateIntertwiningMap_tmul, map_one, mul_one, one_smul]

/-- `ratHomToRationalTateIntertwiningMap` sends `1 ⊗ₜ toRatHom (𝟙 A)` to `IntertwiningMap.id`. -/
theorem ratHomToRationalTateIntertwiningMap_id (ℓ : ℕ) [Fact ℓ.Prime]
    (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    ratHomToRationalTateIntertwiningMap ℓ A A L ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] toRatHom (𝟙 A)) =
      IntertwiningMap.id (rationalGaloisTateRepresentation ℓ A L) := by
  rw [ratHomToRationalTateIntertwiningMap_one_tmul_toRatHom, rationalTateIntertwiningMap_id]

/-- Compatibility of `ratHomToRationalTateIntertwiningMap` with `RatHom.comp (toRatHom u)`. -/
theorem ratHomToRationalTateIntertwiningMap_comp_left (ℓ : ℕ) [Fact ℓ.Prime]
    {A B C : AbelianVariety K} (L : Type u) [Field L] [Algebra K L] (u : A ⟶ B)
    (z : ℚ_[ℓ] ⊗[ℚ] RatHom B C) :
    ratHomToRationalTateIntertwiningMap ℓ A C L
        (LinearMap.lTensor ℚ_[ℓ] (RatHom.comp (toRatHom u)) z) =
      (ratHomToRationalTateIntertwiningMap ℓ B C L z).comp
        (rationalTateIntertwiningMap ℓ L u) := by
  refine TensorProduct.inductionOn z (fun c φ ↦ ?_)
    (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, hx, hy, IntertwiningMap.add_comp])
  refine TensorProduct.inductionOn φ (fun q g ↦ ?_) (fun _ _ hx hy ↦ by
    rw [TensorProduct.tmul_add, map_add, map_add, map_add, hx, hy, IntertwiningMap.add_comp])
  rw [← ofMul_toMul g, LinearMap.lTensor_tmul, toRatHom_def, RatHom.comp_tmul, one_mul,
    ratHomToRationalTateIntertwiningMap_tmul, ratHomToRationalTateIntertwiningMap_tmul,
    rationalTateIntertwiningMap_comp, IntertwiningMap.smul_comp]

/-- Compatibility of `ratHomToRationalTateIntertwiningMap` with `RatHom.comp.flip (toRatHom u)`. -/
theorem ratHomToRationalTateIntertwiningMap_comp_right (ℓ : ℕ) [Fact ℓ.Prime]
    {A B C : AbelianVariety K} (L : Type u) [Field L] [Algebra K L] (u : B ⟶ C)
    (z : ℚ_[ℓ] ⊗[ℚ] RatHom A B) :
    ratHomToRationalTateIntertwiningMap ℓ A C L
        (LinearMap.lTensor ℚ_[ℓ] (RatHom.comp.flip (toRatHom u)) z) =
      (rationalTateIntertwiningMap ℓ L u).comp
        (ratHomToRationalTateIntertwiningMap ℓ A B L z) := by
  refine TensorProduct.inductionOn z (fun c φ ↦ ?_)
    (fun _ _ hx hy ↦ by rw [map_add, map_add, map_add, hx, hy, IntertwiningMap.comp_add])
  refine TensorProduct.inductionOn φ (fun q g ↦ ?_) (fun _ _ hx hy ↦ by
    rw [TensorProduct.tmul_add, map_add, map_add, map_add, hx, hy, IntertwiningMap.comp_add])
  rw [← ofMul_toMul g, LinearMap.lTensor_tmul, LinearMap.flip_apply, toRatHom_def, RatHom.comp_tmul,
    mul_one, ratHomToRationalTateIntertwiningMap_tmul, ratHomToRationalTateIntertwiningMap_tmul,
    rationalTateIntertwiningMap_comp, IntertwiningMap.comp_smul]

/-- **Under standard Lean axioms, characteristic-zero characterization of `AreIsogenous` via
`IsogenyCategory K`.** -/
theorem areIsogenous_iff_nonempty_isogenyCategory_iso [CharZero K] (A B : AbelianVariety K) :
    AreIsogenous A B ↔ Nonempty ((toIsogenyCategory K).obj A ≅ (toIsogenyCategory K).obj B) := by
  refine ⟨AreIsogenous.nonempty_isogenyCategory_iso, fun ⟨e⟩ ↦ ?_⟩
  obtain ⟨n, f, hn, hnf⟩ := exists_nat_pos_smul_ratHom (A := A) (B := B) e.hom
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmap : (toIsogenyCategory K).map f = (n : ℚ) • e.hom := hnf.symm
  have : IsIso ((toIsogenyCategory K).map f) := ⟨⟨(n : ℚ)⁻¹ • e.inv, by
    change RatHom.comp ((toIsogenyCategory K).map f) ((n : ℚ)⁻¹ • e.inv) = _
    rw [hmap, map_smul, map_smul, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    exact e.hom_inv_id, by
    change RatHom.comp ((n : ℚ)⁻¹ • e.inv) ((toIsogenyCategory K).map f) = _
    rw [hmap, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hn0, one_smul]
    exact e.inv_hom_id⟩⟩
  exact (areIsogenous_iff A B).mpr
    ⟨f, (isIsogeny_iff_isIso_map_toIsogenyCategory f).mpr inferInstance⟩

/-- Over any field of characteristic zero, the isogeny relation `AreIsogenous` is symmetric. -/
theorem AreIsogenous.symm_of_charZero [CharZero K] {A B : AbelianVariety K}
    (h : AreIsogenous A B) : AreIsogenous B A :=
  (areIsogenous_iff_nonempty_isogenyCategory_iso B A).mpr
    ⟨((areIsogenous_iff_nonempty_isogenyCategory_iso A B).mp h).some.symm⟩

end StandardAxiomsAbelianTate

/-! ### Section 3 (under standard Lean axioms): `ℓ`-adic approximation and faithful-flatness
helpers -/

section PadicApproximationHelpers

variable {K : Type u} [Field K]

private lemma injective_id_add_prime_smul (ℓ : ℕ) [Fact ℓ.Prime] {M : Type*} [AddCommGroup M]
    (u : Module.End ℤ_[ℓ] (TauCeti.TateModule ℓ M)) :
    Function.Injective ((LinearMap.id : Module.End ℤ_[ℓ] (TauCeti.TateModule ℓ M)) +
      (ℓ : ℤ_[ℓ]) • u) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
  have hx' : x = (ℓ : ℤ_[ℓ]) • (-u) x :=
    (eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hx)).trans
      (by rw [LinearMap.smul_apply, LinearMap.neg_apply, smul_neg])
  have hind (n : ℕ) : x = ((ℓ : ℤ_[ℓ]) ^ n) • ((-u) ^ n) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (ℓ : ℤ_[ℓ]) n, pow_succ (-u) n, mul_apply_eq_comp, mul_smul,
        ← map_smul, ← hx', ← ih]
  exact TauCeti.TateModule.eq_zero_of_forall_exists_eq_pow_nsmul fun n ↦
    ⟨((-u) ^ n) x, by rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow]; exact hind n⟩

private lemma exists_hom_approx_of_surjective_tateHomMap (ℓ : ℕ) [Fact ℓ.Prime]
    {A B : AbelianVariety K} {L : Type u} [Field L] [Algebra K L]
    (hsurj : Function.Surjective (tateHomMap ℓ A B L))
    (ψ₀ : (galoisTateRepresentation ℓ A L).IntertwiningMap (galoisTateRepresentation ℓ B L))
    (k : ℕ) :
    ∃ (f : A ⟶ B)
      (α : pointTateModule ℓ A (specOver K L) →ₗ[ℤ_[ℓ]] pointTateModule ℓ B (specOver K L)),
      pointTateModuleMap ℓ f (specOver K L) = ψ₀.toLinearMap + ((ℓ : ℤ_[ℓ]) ^ k) • α := by
  obtain ⟨z, rfl⟩ := hsurj ψ₀
  refine TensorProduct.inductionOn z (fun c h ↦ ?_) (fun z₁ z₂ ih₁ ih₂ ↦ ?_)
  · let n : ℤ := (PadicInt.toZModPow k c).val
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp <|
      (show (n : ℤ_[ℓ]) - c ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ k} by
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_intCast]; simp [n])
    refine ⟨Additive.toMul (n • h), d • pointTateModuleMap ℓ (Additive.toMul h) (specOver K L), ?_⟩
    let φ : Additive (A ⟶ B) →+
        (pointTateModule ℓ A (specOver K L) →ₗ[ℤ_[ℓ]] pointTateModule ℓ B (specOver K L)) :=
      { toFun := fun g ↦ pointTateModuleMap ℓ (Additive.toMul g) (specOver K L)
        map_zero' := pointTateModuleMap_one ℓ A B (specOver K L)
        map_add' := fun g₁ g₂ ↦ pointTateModuleMap_mul ℓ (Additive.toMul g₁)
          (Additive.toMul g₂) (specOver K L) }
    have hEq : pointTateModuleMap ℓ (Additive.toMul (n • h)) (specOver K L) =
        (n : ℤ_[ℓ]) • pointTateModuleMap ℓ (Additive.toMul h) (specOver K L) := by
      simpa [φ, Int.cast_smul_eq_zsmul] using map_zsmul φ n h
    rw [hEq, eq_add_of_sub_eq' hd, add_smul, mul_smul, ← ofMul_toMul h, tateHomMap_tmul,
      IntertwiningMap.toLinearMap_smul, tateIntertwiningMap_def, toMul_ofMul]
  · obtain ⟨f₁, α₁, hf₁⟩ := ih₁; obtain ⟨f₂, α₂, hf₂⟩ := ih₂
    refine ⟨f₁ * f₂, α₁ + α₂, ?_⟩
    have hadd : (tateHomMap ℓ A B L (z₁ + z₂)).toLinearMap =
        (tateHomMap ℓ A B L z₁).toLinearMap + (tateHomMap ℓ A B L z₂).toLinearMap := by
      rw [map_add]; rfl
    rw [pointTateModuleMap_mul, hadd, hf₁, hf₂, smul_add]; abel

private lemma injective_comp_of_padic_approx (ℓ : ℕ) [Fact ℓ.Prime] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N]
    {ψ₀ α : TauCeti.TateModule ℓ M →ₗ[ℤ_[ℓ]] TauCeti.TateModule ℓ N}
    {θ₀ β : TauCeti.TateModule ℓ N →ₗ[ℤ_[ℓ]] TauCeti.TateModule ℓ M} {k : ℕ}
    (hθψ : θ₀.comp ψ₀ = ((ℓ : ℤ_[ℓ]) ^ k) • LinearMap.id) :
    Function.Injective
      ((θ₀ + ((ℓ : ℤ_[ℓ]) ^ (k + 1)) • β).comp (ψ₀ + ((ℓ : ℤ_[ℓ]) ^ (k + 1)) • α)) := by
  let u : Module.End ℤ_[ℓ] (TauCeti.TateModule ℓ M) :=
    θ₀.comp α + β.comp ψ₀ + ((ℓ : ℤ_[ℓ]) ^ (k + 1)) • (β.comp α)
  let E : Module.End ℤ_[ℓ] (TauCeti.TateModule ℓ M) := LinearMap.id + (ℓ : ℤ_[ℓ]) • u
  have heq : (θ₀ + ((ℓ : ℤ_[ℓ]) ^ (k + 1)) • β).comp (ψ₀ + ((ℓ : ℤ_[ℓ]) ^ (k + 1)) • α) =
      ((ℓ : ℤ_[ℓ]) ^ k) • E := by
    rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, hθψ]
    refine LinearMap.ext fun x ↦ ?_
    simp only [E, u, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      map_smul, LinearMap.id_apply, smul_add, smul_smul, pow_succ]
    ring_nf; abel
  rw [heq]; intro x y hxy
  have hsub : (ℓ ^ k) • E (x - y) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow, map_sub, smul_sub,
      ← LinearMap.smul_apply, ← LinearMap.smul_apply, sub_eq_zero]; exact hxy
  exact sub_eq_zero.mp (injective_id_add_prime_smul ℓ u
    ((TauCeti.TateModule.eq_zero_of_pow_nsmul_eq_zero hsub).trans (map_zero E).symm))

private lemma injective_of_lTensor_padic_injective (ℓ : ℕ) [Fact ℓ.Prime] {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] {f : V →ₗ[ℚ] W}
    (hinj : Function.Injective (LinearMap.lTensor ℚ_[ℓ] f)) :
    Function.Injective f := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
  let b := Module.Basis.ofVectorSpace ℚ V
  have htv : (1 : ℚ_[ℓ]) ⊗ₜ[ℚ] v = 0 := hinj <| by
    rw [LinearMap.lTensor_tmul, LinearMap.mem_ker.mp hv, TensorProduct.tmul_zero, map_zero]
  refine b.ext_elem fun i ↦ ?_
  rw [map_zero, Finsupp.zero_apply]
  have hrepr := congrArg (fun z ↦ (b.baseChange ℚ_[ℓ]).repr z i) htv
  rw [Module.Basis.baseChange_repr_tmul, map_zero, Finsupp.zero_apply, Algebra.smul_def,
    mul_one] at hrepr
  exact (algebraMap ℚ ℚ_[ℓ]).injective (hrepr.trans (map_zero _).symm)

private lemma bijective_rationalTateIntertwiningMap_of_injective_pointTateModuleMap
    (ℓ : ℕ) [Fact ℓ.Prime] {C : AbelianVariety K} {L : Type u} [Field L] [Algebra K L]
    (hℓ : (ℓ : L) ≠ 0) {u : C ⟶ C}
    (hinj : Function.Injective (pointTateModuleMap ℓ u (specOver K L))) :
    Function.Bijective (rationalTateIntertwiningMap ℓ L u).toLinearMap := by
  have := finiteDimensional_rationalTateModule ℓ C L hℓ
  have hinj_rat : Function.Injective (rationalTateIntertwiningMap ℓ L u).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    obtain ⟨k, x, hkx⟩ := exists_pow_smul_eq_tmul_rationalTateModule ℓ v
    have hx : x = 0 := hinj <| (injective_mk_rationalTateModule ℓ C L <| by
      change (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] pointTateModuleMap ℓ u (specOver K L) x =
        (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] 0
      rw [TensorProduct.tmul_zero, ← rationalTateIntertwiningMap_apply_tmul, ← hkx, map_smul,
        show rationalTateIntertwiningMap ℓ L u v = 0 from LinearMap.mem_ker.mp hv, smul_zero]).trans
      (map_zero _).symm
    rw [hx, TensorProduct.tmul_zero] at hkx
    exact (smul_eq_zero.mp hkx).resolve_left
      (pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero))
  exact ⟨hinj_rat, LinearMap.injective_iff_surjective.mp hinj_rat⟩

private lemma comp_lattice_eq_pow_smul (ℓ : ℕ) [Fact ℓ.Prime] {A B : AbelianVariety K}
    {L : Type u} [Field L] [Algebra K L] {N₁ N₂ : ℕ}
    (ψ : (rationalGaloisTateRepresentation ℓ A L).Equiv (rationalGaloisTateRepresentation ℓ B L))
    {ψ₀ : (galoisTateRepresentation ℓ A L).IntertwiningMap (galoisTateRepresentation ℓ B L)}
    {θ₀ : (galoisTateRepresentation ℓ B L).IntertwiningMap (galoisTateRepresentation ℓ A L)}
    (hψ₀ : ∀ x, (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] ψ₀ x = ((ℓ : ℚ_[ℓ]) ^ N₁) • ψ ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] x))
    (hθ₀ : ∀ y, (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] θ₀ y =
      ((ℓ : ℚ_[ℓ]) ^ N₂) • ψ.symm ((1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] y)) :
    θ₀.toLinearMap.comp ψ₀.toLinearMap = ((ℓ : ℤ_[ℓ]) ^ (N₁ + N₂)) • LinearMap.id :=
  LinearMap.ext fun x ↦ injective_mk_rationalTateModule ℓ A L <| by
    change (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] θ₀ (ψ₀ x) = (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] (((ℓ : ℤ_[ℓ]) ^ (N₁ + N₂)) • x)
    rw [hθ₀ (ψ₀ x), hψ₀ x, map_smul, smul_smul, mul_comm, ← pow_add, ψ.symm_apply_apply,
      TensorProduct.tmul_smul, ← algebraMap_smul ℚ_[ℓ], map_pow, map_natCast]; rfl

end PadicApproximationHelpers

/-! ### Section 3b (under standard Lean axioms): Rational Tate-bijection transfer lemmas -/

section StandardAxiomsTateTransfers

variable {K : Type u} [Field K]

/-- Under standard Lean axioms, transfer: whenever `tateHomMap ℓ A B L` is bijective and `(ℓ : L)
≠ 0`, the rational
Tate intertwining map `ℚ_[ℓ] ⊗[ℚ] RatHom A B → Hom_{Gal(L/K)}(V_ℓ(A, L), V_ℓ(B, L))` is
bijective. -/
theorem bijective_ratHomToRationalTateIntertwiningMap_of_tateHom_bijective (ℓ : ℕ) [Fact ℓ.Prime]
    (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] (hℓ : (ℓ : L) ≠ 0)
    (hTate : Function.Bijective (tateHomMap ℓ A B L)) :
    Function.Bijective (ratHomToRationalTateIntertwiningMap ℓ A B L) := by
  rw [ratHomToRationalTateIntertwiningMap_def]
  let e := LinearEquiv.ofBijective (tateHomMap ℓ A B L) hTate
  have heq : LinearMap.baseChange ℚ_[ℓ] (tateHomMap ℓ A B L) =
      (LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ e).toLinearMap :=
    LinearMap.ext fun v ↦ TensorProduct.inductionOn v
      (fun a m ↦ by
        rw [LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul,
          LinearEquiv.ofBijective_apply])
      (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
  exact (baseChangeIntertwiningMap_bijective ℓ A B L hℓ).comp <|
    (show Function.Bijective (LinearMap.baseChange ℚ_[ℓ] (tateHomMap ℓ A B L))
      from by rw [heq]; exact (LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ e).bijective).comp <|
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] _).symm.bijective.comp
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℚ_[ℓ] ℚ_[ℓ] _).bijective

/-- standard Lean axioms `ℚ_[ℓ]`-linear equivalence
`ℚ_[ℓ] ⊗[ℚ] RatHom A B ≃ₗ[ℚ_[ℓ]] Hom_G(V_ℓ(A, L), V_ℓ(B, L))` associated to any bijection
`tateHomMap ℓ A B L`. -/
def ratHomRationalTateLinearEquivOfBijective (ℓ : ℕ) [Fact ℓ.Prime]
    (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] (hℓ : (ℓ : L) ≠ 0)
    (hTate : Function.Bijective (tateHomMap ℓ A B L)) :
    (ℚ_[ℓ] ⊗[ℚ] RatHom A B) ≃ₗ[ℚ_[ℓ]]
      (rationalGaloisTateRepresentation ℓ A L).IntertwiningMap
        (rationalGaloisTateRepresentation ℓ B L) :=
  LinearEquiv.ofBijective (ratHomToRationalTateIntertwiningMap ℓ A B L)
    (bijective_ratHomToRationalTateIntertwiningMap_of_tateHom_bijective ℓ A B L hℓ hTate)

/-- Evaluating `ratHomRationalTateLinearEquivOfBijective` on `z` equals
`ratHomToRationalTateIntertwiningMap ℓ A B L z`. -/
@[simp]
theorem ratHomRationalTateLinearEquivOfBijective_apply (ℓ : ℕ) [Fact ℓ.Prime]
    (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] (hℓ : (ℓ : L) ≠ 0)
    (hTate : Function.Bijective (tateHomMap ℓ A B L)) (z : ℚ_[ℓ] ⊗[ℚ] RatHom A B) :
    ratHomRationalTateLinearEquivOfBijective ℓ A B L hℓ hTate z =
      ratHomToRationalTateIntertwiningMap ℓ A B L z := by rfl

/-- Under standard Lean axioms, finite-dimensionality transfer: if `tateHomMap ℓ A B L` is
bijective for some prime
`ℓ` invertible in `L`, then `RatHom A B` is finite-dimensional over `ℚ`. -/
theorem finiteDimensional_ratHom_of_tateHom_bijective (ℓ : ℕ) [Fact ℓ.Prime]
    (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] (hℓ : (ℓ : L) ≠ 0)
    (hTate : Function.Bijective (tateHomMap ℓ A B L)) :
    FiniteDimensional ℚ (RatHom A B) := by
  have := finiteDimensional_rationalTateModule ℓ A L hℓ
  have := finiteDimensional_rationalTateModule ℓ B L hℓ
  let toLin : ((rationalGaloisTateRepresentation ℓ A L).IntertwiningMap
        (rationalGaloisTateRepresentation ℓ B L)) →ₗ[ℚ_[ℓ]]
      (rationalTateModule ℓ A L →ₗ[ℚ_[ℓ]] rationalTateModule ℓ B L) :=
    { toFun := IntertwiningMap.toLinearMap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have := FiniteDimensional.of_injective toLin fun _ _ h ↦ IntertwiningMap.ext h
  have := (ratHomRationalTateLinearEquivOfBijective ℓ A B L hℓ hTate).symm.finiteDimensional
  let b := Module.Basis.ofVectorSpace ℚ (RatHom A B)
  have := Module.Finite.finite_basis (b.baseChange ℚ_[ℓ])
  exact Module.Finite.of_basis b

/-- Under standard Lean axioms, dimension equality transfer: whenever `tateHomMap ℓ A B L` is
bijective and
`(ℓ : L) ≠ 0`, `finrank ℚ_[ℓ] (Hom_G(V_ℓ A, V_ℓ B)) = finrank ℚ (RatHom A B)`. -/
theorem finrank_rationalTateIntertwiningMap_eq_finrank_ratHom_of_tateHom_bijective
    (ℓ : ℕ) [Fact ℓ.Prime] (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]
    (hℓ : (ℓ : L) ≠ 0) (hTate : Function.Bijective (tateHomMap ℓ A B L)) :
    Module.finrank ℚ_[ℓ]
        ((rationalGaloisTateRepresentation ℓ A L).IntertwiningMap
          (rationalGaloisTateRepresentation ℓ B L)) =
      Module.finrank ℚ (RatHom A B) := by
  have := finiteDimensional_ratHom_of_tateHom_bijective ℓ A B L hℓ hTate
  rw [← (ratHomRationalTateLinearEquivOfBijective ℓ A B L hℓ hTate).finrank_eq,
    Module.finrank_baseChange (R := ℚ_[ℓ]) (S := ℚ)]

end StandardAxiomsTateTransfers

/-! ### Section 4 (`@[megatheorem_corollary]`): Rational bijection, isogeny equivalence, and
`ℓ`-independence over number fields -/

section FaltingsGaloisIsogenyCorollaries

variable (K : Type u) [Field K] [NumberField K]

/-- **Rational Tate isogeny theorem, finite-dimensionality, and intertwiner dimension**: over an
algebraic number field `K` and for any prime `ℓ` and abelian varieties `A, B / K`:
1. `ratHomToRationalTateIntertwiningMap ℓ A B (AlgebraicClosure K)` is bijective (yielding a
   `ℚ_[ℓ]`-linear equivalence via `ratHomRationalTateLinearEquivOfBijective`);
2. `RatHom A B` is finite-dimensional over `ℚ`;
3. `finrank ℚ_[ℓ] (Hom_{Gal(K̄/K)}(V_ℓ(A, K̄), V_ℓ(B, K̄))) = finrank ℚ (RatHom A B)`. -/
@[megatheorem_corollary]
theorem faltings_ratHom_tate_consequences (ℓ : ℕ) [Fact ℓ.Prime] (A B : AbelianVariety K) :
    Function.Bijective (ratHomToRationalTateIntertwiningMap ℓ A B (AlgebraicClosure K)) ∧
      FiniteDimensional ℚ (RatHom A B) ∧
      Module.finrank ℚ_[ℓ]
          ((rationalGaloisTateRepresentation ℓ A (AlgebraicClosure K)).IntertwiningMap
            (rationalGaloisTateRepresentation ℓ B (AlgebraicClosure K))) =
        Module.finrank ℚ (RatHom A B) := by
  have hℓ : (ℓ : AlgebraicClosure K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have hTate := faltings_tate_hom_bijective K ℓ A B
  exact ⟨bijective_ratHomToRationalTateIntertwiningMap_of_tateHom_bijective ℓ A B
      (AlgebraicClosure K) hℓ hTate,
    finiteDimensional_ratHom_of_tateHom_bijective ℓ A B (AlgebraicClosure K) hℓ hTate,
    finrank_rationalTateIntertwiningMap_eq_finrank_ratHom_of_tateHom_bijective ℓ A B
      (AlgebraicClosure K) hℓ hTate⟩

/-- **General Galois characterization of `K`-isogeny classes and isogeny-category isomorphisms**:
for arbitrary abelian varieties `A, B` over a number field `K` and any prime `ℓ`,
`AreIsogenous A B ↔ Nonempty (V_ℓ(A, K̄) ≃ V_ℓ(B, K̄))`, and equivalently
`Nonempty (A ≅ B in IsogenyCategory K) ↔ Nonempty (V_ℓ(A, K̄) ≃ V_ℓ(B, K̄))`. -/
@[megatheorem_corollary]
theorem areIsogenous_iff_nonempty_rationalGaloisTateEquiv (ℓ : ℕ) [Fact ℓ.Prime]
    (A B : AbelianVariety K) :
    (AreIsogenous A B ↔
      Nonempty ((rationalGaloisTateRepresentation ℓ A (AlgebraicClosure K)).Equiv
        (rationalGaloisTateRepresentation ℓ B (AlgebraicClosure K)))) ∧
      (Nonempty ((toIsogenyCategory K).obj A ≅ (toIsogenyCategory K).obj B) ↔
        Nonempty ((rationalGaloisTateRepresentation ℓ A (AlgebraicClosure K)).Equiv
          (rationalGaloisTateRepresentation ℓ B (AlgebraicClosure K)))) := by
  have hmain : AreIsogenous A B ↔
      Nonempty ((rationalGaloisTateRepresentation ℓ A (AlgebraicClosure K)).Equiv
        (rationalGaloisTateRepresentation ℓ B (AlgebraicClosure K))) := by
    let Kbar := AlgebraicClosure K
    refine ⟨fun h ↦ let ⟨_, hf⟩ := (areIsogenous_iff A B).mp h
      ⟨PaperLib.AlgebraicGeometry.AbelianVariety.IsIsogeny.rationalGaloisTateEquiv hf ℓ Kbar⟩,
      fun ⟨ψ⟩ ↦ ?_⟩
    have hℓ : (ℓ : Kbar) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
    have := finite_pointTateModule ℓ A Kbar hℓ; have := finite_pointTateModule ℓ B Kbar hℓ
    obtain ⟨N₁, ψ₀, hψ₀⟩ := exists_lattice_intertwiningMap ℓ ψ.toIntertwiningMap
    obtain ⟨N₂, θ₀, hθ₀⟩ := exists_lattice_intertwiningMap ℓ ψ.symm.toIntertwiningMap
    have hθψ := comp_lattice_eq_pow_smul ℓ ψ hψ₀ hθ₀
    have hψθ := (add_comm N₂ N₁) ▸ comp_lattice_eq_pow_smul ℓ ψ.symm hθ₀ hψ₀
    obtain ⟨f, α, hf⟩ := exists_hom_approx_of_surjective_tateHomMap ℓ
      (faltings_tate_hom_surjective K ℓ A B) ψ₀ (N₁ + N₂ + 1)
    obtain ⟨h, β, hh⟩ := exists_hom_approx_of_surjective_tateHomMap ℓ
      (faltings_tate_hom_surjective K ℓ B A) θ₀ (N₁ + N₂ + 1)
    have hbij_fh := bijective_rationalTateIntertwiningMap_of_injective_pointTateModuleMap ℓ hℓ
      (u := f ≫ h)
      (by rw [pointTateModuleMap_comp, hh, hf]; exact injective_comp_of_padic_approx ℓ hθψ)
    have hbij_hf := bijective_rationalTateIntertwiningMap_of_injective_pointTateModuleMap ℓ hℓ
      (u := h ≫ f)
      (by rw [pointTateModuleMap_comp, hf, hh]; exact injective_comp_of_padic_approx ℓ hψθ)
    have hAA := faltings_ratHom_tate_consequences K ℓ A A
    have hBB := faltings_ratHom_tate_consequences K ℓ B B
    have := hAA.2.1; have := hBB.2.1
    have hsurj_R : Function.Surjective (RatHom.comp (toRatHom (f ≫ h))) :=
      LinearMap.injective_iff_surjective.mp <| injective_of_lTensor_padic_injective ℓ fun _ _ hz ↦
        hAA.1.1 <| by
          have hEq := congrArg (ratHomToRationalTateIntertwiningMap ℓ A A Kbar) hz
          rw [ratHomToRationalTateIntertwiningMap_comp_left,
            ratHomToRationalTateIntertwiningMap_comp_left] at hEq
          refine IntertwiningMap.ext <| LinearMap.ext fun w ↦ ?_
          obtain ⟨v, rfl⟩ := hbij_fh.2 w; exact congrArg (fun g ↦ g.toLinearMap v) hEq
    have hsurj_L : Function.Surjective (RatHom.comp.flip (toRatHom (h ≫ f))) :=
      LinearMap.injective_iff_surjective.mp <| injective_of_lTensor_padic_injective ℓ fun _ _ hz ↦
        hBB.1.1 <| by
          have hEq := congrArg (ratHomToRationalTateIntertwiningMap ℓ B B Kbar) hz
          rw [ratHomToRationalTateIntertwiningMap_comp_right,
            ratHomToRationalTateIntertwiningMap_comp_right] at hEq
          exact IntertwiningMap.ext <| LinearMap.ext fun v ↦
            hbij_hf.1 (congrArg (fun g ↦ g.toLinearMap v) hEq)
    obtain ⟨qR, hqR⟩ := hsurj_R (toRatHom (𝟙 A)); obtain ⟨qL, hqL⟩ := hsurj_L (toRatHom (𝟙 B))
    let r : (toIsogenyCategory K).obj B ⟶ (toIsogenyCategory K).obj A := RatHom.comp (toRatHom h) qR
    let l : (toIsogenyCategory K).obj B ⟶ (toIsogenyCategory K).obj A := RatHom.comp qL (toRatHom h)
    have hfr : (toIsogenyCategory K).map f ≫ r = 𝟙 _ := by
      change RatHom.comp (toRatHom f) (RatHom.comp (toRatHom h) qR) = toRatHom (𝟙 A)
      rw [← RatHom.comp_assoc, RatHom.comp_toRatHom, hqR]
    have hlf : l ≫ (toIsogenyCategory K).map f = 𝟙 _ := by
      change RatHom.comp (RatHom.comp qL (toRatHom h)) (toRatHom f) = toRatHom (𝟙 B)
      rw [RatHom.comp_assoc, RatHom.comp_toRatHom]; exact hqL
    have hlr : l = r := by
      rw [← Category.comp_id l, ← hfr, ← Category.assoc, hlf, Category.id_comp]
    have : IsIso ((toIsogenyCategory K).map f) := ⟨⟨r, hfr, hlr ▸ hlf⟩⟩
    exact (areIsogenous_iff A B).mpr
      ⟨f, (isIsogeny_iff_isIso_map_toIsogenyCategory f).mpr inferInstance⟩
  exact ⟨hmain, (areIsogenous_iff_nonempty_isogenyCategory_iso A B).symm.trans hmain⟩

/-- **`ℓ`-independence of Galois intertwiner dimension and representation equivalence** over a
number field `K`: for any two primes `ℓ₁, ℓ₂`,
`dim_{ℚ_[ℓ₁]} Hom_G(V_{ℓ₁} A, V_{ℓ₁} B) = dim_{ℚ_[ℓ₂]} Hom_G(V_{ℓ₂} A, V_{ℓ₂} B)` and
`Nonempty (V_{ℓ₁}(A, K̄) ≃ V_{ℓ₁}(B, K̄)) ↔ Nonempty (V_{ℓ₂}(A, K̄) ≃ V_{ℓ₂}(B, K̄))`. -/
@[megatheorem_corollary]
theorem faltings_tate_ell_independence (ℓ₁ ℓ₂ : ℕ) [Fact ℓ₁.Prime] [Fact ℓ₂.Prime]
    (A B : AbelianVariety K) :
    Module.finrank ℚ_[ℓ₁]
        ((rationalGaloisTateRepresentation ℓ₁ A (AlgebraicClosure K)).IntertwiningMap
          (rationalGaloisTateRepresentation ℓ₁ B (AlgebraicClosure K))) =
      Module.finrank ℚ_[ℓ₂]
        ((rationalGaloisTateRepresentation ℓ₂ A (AlgebraicClosure K)).IntertwiningMap
          (rationalGaloisTateRepresentation ℓ₂ B (AlgebraicClosure K))) ∧
      (Nonempty ((rationalGaloisTateRepresentation ℓ₁ A (AlgebraicClosure K)).Equiv
          (rationalGaloisTateRepresentation ℓ₁ B (AlgebraicClosure K))) ↔
        Nonempty ((rationalGaloisTateRepresentation ℓ₂ A (AlgebraicClosure K)).Equiv
          (rationalGaloisTateRepresentation ℓ₂ B (AlgebraicClosure K)))) :=
  ⟨(faltings_ratHom_tate_consequences K ℓ₁ A B).2.2.trans
      (faltings_ratHom_tate_consequences K ℓ₂ A B).2.2.symm,
    (areIsogenous_iff_nonempty_rationalGaloisTateEquiv K ℓ₁ A B).1.symm.trans
      (areIsogenous_iff_nonempty_rationalGaloisTateEquiv K ℓ₂ A B).1⟩

end FaltingsGaloisIsogenyCorollaries

/-! ### Section 5 (under standard Lean axioms): Nontrivial witnesses and `trivial K` base cases -/

section StandardAxiomsWitnesses

private lemma subsingleton_tensor_right {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Subsingleton N] : Subsingleton (M ⊗[R] N) :=
  ⟨fun x y ↦ by
    have hz : ∀ t : M ⊗[R] N, t = 0 := fun t ↦ TensorProduct.inductionOn t
      (fun _ n ↦ by rw [Subsingleton.elim n 0, TensorProduct.tmul_zero])
      (fun _ _ ha hb ↦ by rw [ha, hb, add_zero])
    rw [hz x, hz y]⟩

/-- Under standard Lean axioms, witness on `E : y² = x³ - x` over `ℚ`: `E.dim = 1`, `T_2(E, ℚ̄)`
is finite and free
over `ℤ_[2]`, and `V_2(E, ℚ̄)` is finite-dimensional over `ℚ_[2]`. -/
theorem exists_rat_elliptic_finite_free_tateModule :
    ∃ (E : AbelianVariety ℚ), E.dim = 1 ∧
      Module.Finite ℤ_[2] (pointTateModule 2 E (specOver ℚ (AlgebraicClosure ℚ))) ∧
      Module.Free ℤ_[2] (pointTateModule 2 E (specOver ℚ (AlgebraicClosure ℚ))) ∧
      FiniteDimensional ℚ_[2] (rationalTateModule 2 E (AlgebraicClosure ℚ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have : W.IsElliptic := ⟨Ne.isUnit <| by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]⟩
  have h2 : ((2 : ℕ) : AlgebraicClosure ℚ) ≠ 0 := by norm_num
  exact ⟨W.toAbelianVariety, W.dim_toAbelianVariety,
    finite_pointTateModule 2 _ _ h2, free_pointTateModule 2 _ _ h2,
    finiteDimensional_rationalTateModule 2 _ _ h2⟩

/-- Base case (under standard Lean axioms): `pointTateModule ℓ (trivial K) (specOver K L)` is a
subsingleton. -/
theorem subsingleton_pointTateModule_trivial (K : Type u) [Field K] (ℓ : ℕ)
    (L : Type u) [Field L] [Algebra K L] :
    Subsingleton (pointTateModule ℓ (trivial K) (specOver K L)) := by
  have : IsIso (trivial K).toOver.hom := (isIso_toOver_hom_iff (trivial K)).mpr (dim_trivial K)
  have : Subsingleton (PointGroup (trivial K) (specOver K L)) := ⟨fun x y ↦ PointGroup.ext <| by
    ext1; rw [← cancel_mono (trivial K).toOver.hom, Over.w (PointGroup.toPoint x),
      Over.w (PointGroup.toPoint y)]⟩
  exact ⟨fun _ _ ↦ TauCeti.TateModule.ext fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩

/-- Base case (under standard Lean axioms): `rationalTateModule ℓ (trivial K) L` is a subsingleton.
-/
theorem subsingleton_rationalTateModule_trivial (K : Type u) [Field K] (ℓ : ℕ) [Fact ℓ.Prime]
    (L : Type u) [Field L] [Algebra K L] : Subsingleton (rationalTateModule ℓ (trivial K) L) := by
  have := subsingleton_pointTateModule_trivial K ℓ L; exact subsingleton_tensor_right

/-- Base case (under standard Lean axioms): `rationalTateModule ℓ (trivial K) L` has
`ℚ_[ℓ]`-dimension `0`. -/
theorem finrank_rationalTateModule_trivial (K : Type u) [Field K] (ℓ : ℕ) [Fact ℓ.Prime]
    (L : Type u) [Field L] [Algebra K L] :
    Module.finrank ℚ_[ℓ] (rationalTateModule ℓ (trivial K) L) = 0 := by
  have := subsingleton_rationalTateModule_trivial K ℓ L; exact Module.finrank_zero_of_subsingleton

/-- Base case (under standard Lean axioms): `ratHomToRationalTateIntertwiningMap` is bijective on
`trivial K`. -/
theorem ratHomToRationalTateIntertwiningMap_bijective_trivial_left
    {K : Type u} [Field K] (ℓ : ℕ) [Fact ℓ.Prime] (B : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] :
    Function.Bijective (ratHomToRationalTateIntertwiningMap ℓ (trivial K) B L) := by
  have : Subsingleton (trivial K ⟶ B) :=
    ⟨((isZero_iff_dim_eq_zero (trivial K)).mpr (dim_trivial K)).eq_of_src⟩
  have : Subsingleton (Additive (trivial K ⟶ B)) := Additive.toMul.injective.subsingleton
  have : Subsingleton (RatHom (trivial K) B) := subsingleton_tensor_right
  have : Subsingleton (ℚ_[ℓ] ⊗[ℚ] RatHom (trivial K) B) := subsingleton_tensor_right
  have := subsingleton_rationalTateModule_trivial K ℓ L
  have : Subsingleton ((rationalGaloisTateRepresentation ℓ (trivial K) L).IntertwiningMap
      (rationalGaloisTateRepresentation ℓ B L)) :=
    ⟨fun _ _ ↦ IntertwiningMap.ext (LinearMap.ext fun v ↦ by
      rw [Subsingleton.elim v 0, map_zero, map_zero])⟩
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

end StandardAxiomsWitnesses

end

end TauCeti.AlgebraicGeometry.AbelianVariety
