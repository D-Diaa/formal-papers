module

public import PaperLib.Topology.MetricSpace.EuclideanDistortion.CyclicOrbitDistortion
public import PaperLib.Topology.MetricSpace.EuclideanDistortion.EquivariantEmbedding
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Euclidean Contortion of a Finite Group

This module defines the Euclidean contortion $\Upsilon(G) \in [1, \infty]$ of a finite group $G$
and establishes its fundamental bounds, low-order evaluations, and subnormal-series inequalities
under standard Lean axioms:

1. **Definition and representation bound** (`Metric.groupContortion`, `Metric.groupContortion_def`,
   `Metric.one_le_groupContortion`, `Metric.hilbertDistortion_orbitQuotient_le_groupContortion`,
   `Metric.hilbertDistortion_orbitRelQuotient_le_groupContortion_of_linear`,
   `Metric.groupContortion_congr`): $\Upsilon(G)$ is the supremum of $c_2(V / G)$ over all
   finite-dimensional orthogonal representations $V$ of $G$, bounding $c_2(V / G)$ for every
   universe-polymorphic finite-dimensional real orthogonal representation $V$.
2. **Quotient distortion inequality**
   (`Metric.hilbertDistortion_orbitRelQuotient_le_groupContortion_mul`): if a finite group $G$
   acts by isometries on a metric space $X$, then $c_2(X / G) \le \Upsilon(G) \cdot c_2(X)$.
3. **Exact evaluations for orders at most $3$** (`Metric.groupContortion_eq_one_of_card_eq_one`,
   `Metric.groupContortion_eq_sqrt_two_of_card_eq_two`,
   `Metric.groupContortion_eq_three_halves_of_card_eq_three`,
   `Metric.groupContortion_of_card_le_three`): $\Upsilon(G) = 1$, $\sqrt{2}$, and $3/2$ when
   $|G| = 1, 2, 3$ respectively.
4. **Quotient, normal-subgroup, and subnormal-series bounds**
   (`Metric.groupContortion_quotient_le`, `Metric.groupContortion_le_quotient_mul_subgroup`,
   `Metric.groupContortion_le_prod_subnormal`): for every normal subgroup $N \trianglelefteq G$,
   $\Upsilon(G / N) \le \Upsilon(G) \le \Upsilon(G / N) \cdot \Upsilon(N)$, and consequently
   $\Upsilon(G) \le \prod_{i=0}^{r-1} \Upsilon(G_{i+1} / G_i)$ for any subnormal series
   $1 = G_0 \trianglelefteq \cdots \trianglelefteq G_r = G$.
5. **Concrete witnesses** (`Metric.groupContortion_multiplicative_zmod_two`,
   `Metric.one_lt_groupContortion_multiplicative_zmod_two`,
   `Metric.groupContortion_multiplicative_zmod_three`, `Metric.groupContortion_units_int`).
-/

public section

open Filter Function Set
open scoped BigOperators ENNReal InnerProductSpace MulAction NNReal PaperLib.MulAction

namespace Metric

universe u v

@[instance_reducible]
private def repMulAction {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : MulAction G V where
  smul g v := ρ g v
  one_smul v := by
    change ρ 1 v = v
    rw [map_one, LinearIsometryEquiv.coe_one, id_eq]
  mul_smul g₁ g₂ v := by
    change ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v)
    rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]

/-! ### Definition and Representation Bounds -/

section GroupContortionDef

/-- The **Euclidean contortion** $\Upsilon(G) \in [1, \infty]$ of a finite group $G$, defined as
the supremum of
`Metric.hilbertDistortion (MulAction.orbitRel.Quotient G (EuclideanSpace ℝ (Fin n)))`
over all $n \in \mathbb{N}$ and all orthogonal representations
$\rho \colon G \to^* (\mathbb{R}^n \simeq^{\mathrm{li}}_{\mathbb{R}} \mathbb{R}^n)$. -/
@[expose]
noncomputable def groupContortion (G : Type*) [Group G] : ℝ≥0∞ :=
  ⨆ (n : ℕ) (ρ : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))),
    let m : MulAction G (EuclideanSpace ℝ (Fin n)) :=
      { smul := fun g v ↦ ρ g v
        one_smul := fun v ↦ by
          change ρ 1 v = v
          rw [map_one, LinearIsometryEquiv.coe_one, id_eq]
        mul_smul := fun g₁ g₂ v ↦ by
          change ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v)
          rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply] }
    let iso : @IsIsometricSMul G (EuclideanSpace ℝ (Fin n)) _ m.toSMul :=
      ⟨fun g ↦ (ρ g).isometry⟩
    @hilbertDistortion (MulAction.orbitRel.Quotient G (EuclideanSpace ℝ (Fin n)))
      (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G
        (EuclideanSpace ℝ (Fin n)) _ _ m iso)

/-- Definitional unfolding of `Metric.groupContortion`. -/
theorem groupContortion_def (G : Type*) [Group G] :
    groupContortion G =
      ⨆ (n : ℕ) (ρ : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))),
        let m : MulAction G (EuclideanSpace ℝ (Fin n)) :=
          { smul := fun g v ↦ ρ g v
            one_smul := fun v ↦ by
              change ρ 1 v = v
              rw [map_one, LinearIsometryEquiv.coe_one, id_eq]
            mul_smul := fun g₁ g₂ v ↦ by
              change ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v)
              rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply] }
        let iso : @IsIsometricSMul G (EuclideanSpace ℝ (Fin n)) _ m.toSMul :=
          ⟨fun g ↦ (ρ g).isometry⟩
        @hilbertDistortion (MulAction.orbitRel.Quotient G (EuclideanSpace ℝ (Fin n)))
          (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G (EuclideanSpace ℝ (Fin n))
            _ _ m iso) := rfl

private lemma le_groupContortion {G : Type*} [Group G] (n : ℕ)
    (ρ : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) :
    let m : MulAction G (EuclideanSpace ℝ (Fin n)) := repMulAction ρ
    let iso : @IsIsometricSMul G (EuclideanSpace ℝ (Fin n)) _ m.toSMul :=
      ⟨fun g ↦ (ρ g).isometry⟩
    @hilbertDistortion (MulAction.orbitRel.Quotient G (EuclideanSpace ℝ (Fin n)))
      (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G (EuclideanSpace ℝ (Fin n))
        _ _ m iso) ≤ groupContortion G := by
  intro m iso
  rw [groupContortion_def]
  refine le_iSup_of_le n ?_
  refine le_iSup (fun ρ' : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) ↦
    let m' : MulAction G (EuclideanSpace ℝ (Fin n)) :=
      { smul := fun g v ↦ ρ' g v
        one_smul := fun v ↦ by
          change ρ' 1 v = v
          rw [map_one, LinearIsometryEquiv.coe_one, id_eq]
        mul_smul := fun g₁ g₂ v ↦ by
          change ρ' (g₁ * g₂) v = ρ' g₁ (ρ' g₂ v)
          rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply] }
    let iso' : @IsIsometricSMul G (EuclideanSpace ℝ (Fin n)) _ m'.toSMul :=
      ⟨fun g ↦ (ρ' g).isometry⟩
    @hilbertDistortion (MulAction.orbitRel.Quotient G (EuclideanSpace ℝ (Fin n)))
      (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G (EuclideanSpace ℝ (Fin n))
        _ _ m' iso')) ρ

/-- Every finite group has Euclidean contortion at least `1`. -/
theorem one_le_groupContortion (G : Type*) [Group G] :
    1 ≤ groupContortion G := by
  let ρ0 : G →* (EuclideanSpace ℝ (Fin 0) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0)) := 1
  let m0 : MulAction G (EuclideanSpace ℝ (Fin 0)) := repMulAction ρ0
  let iso0 : @IsIsometricSMul G (EuclideanSpace ℝ (Fin 0)) _ m0.toSMul :=
    ⟨fun g ↦ (ρ0 g).isometry⟩
  exact (@one_le_hilbertDistortion (MulAction.orbitRel.Quotient G (EuclideanSpace ℝ (Fin 0)))
    (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G (EuclideanSpace ℝ (Fin 0))
      _ _ m0 iso0)).trans (le_groupContortion 0 ρ0)

/-- Every finite-dimensional real orthogonal representation `ρ` of `G` on `V` (in any universe)
satisfies `c₂(V / G) ≤ groupContortion G`. -/
theorem hilbertDistortion_orbitQuotient_le_groupContortion
    (G : Type*) [Group G] {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (ρ : G →* (V ≃ₗᵢ[ℝ] V)) :
    let m : MulAction G V :=
      { smul := fun g v ↦ ρ g v
        one_smul := fun v ↦ by
          change ρ 1 v = v
          rw [map_one, LinearIsometryEquiv.coe_one, id_eq]
        mul_smul := fun g₁ g₂ v ↦ by
          change ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v)
          rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply] }
    let iso : @IsIsometricSMul G V _ m.toSMul := ⟨fun g ↦ (ρ g).isometry⟩
    @hilbertDistortion (MulAction.orbitRel.Quotient G V)
      (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G V _ _ m iso) ≤
      groupContortion G := by
  intro m iso
  let b := stdOrthonormalBasis ℝ V
  let n := Module.finrank ℝ V
  let E := EuclideanSpace ℝ (Fin n)
  let ρE : G →* (E ≃ₗᵢ[ℝ] E) :=
    { toFun := fun g ↦ (b.repr.symm.trans (ρ g)).trans b.repr
      map_one' := by ext v i; simp
      map_mul' := fun g₁ g₂ ↦ by ext v i; simp [map_mul] }
  let mE : MulAction G E := repMulAction ρE
  let isoE : @IsIsometricSMul G E _ mE.toSMul := ⟨fun g ↦ (ρE g).isometry⟩
  have heq : @hilbertDistortion (MulAction.orbitRel.Quotient G V)
        (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G V _ _ m iso) =
      @hilbertDistortion (MulAction.orbitRel.Quotient G E)
        (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G E _ _ mE isoE) := by
    refine @hilbertDistortion_orbitRelQuotient_eq_of_equivariant G V G E _ _ m iso _ _ mE isoE
      (MulEquiv.refl G) b.repr.toIsometryEquiv fun g v ↦ ?_
    change b.repr (ρ g v) = ρE g (b.repr v)
    simp [ρE]
  rw [heq]
  exact le_groupContortion n ρE

/-- A linear isometric action of a finite group `G` on a finite-dimensional real inner product
space `V` satisfies `c₂(V / G) ≤ groupContortion G`. -/
theorem hilbertDistortion_orbitRelQuotient_le_groupContortion_of_linear
    (G : Type*) [Group G] (V : Type u) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MulAction G V] [IsIsometricSMul G V]
    (hlin : ∀ g : G, IsLinearMap ℝ fun v : V ↦ g • v) :
    hilbertDistortion (MulAction.orbitRel.Quotient G V) ≤ groupContortion G := by
  let ρ : G →* (V ≃ₗᵢ[ℝ] V) :=
    { toFun := fun g ↦
        { toLinearEquiv :=
            { toFun := fun v ↦ g • v
              map_add' := (hlin g).map_add
              map_smul' := (hlin g).map_smul
              invFun := fun v ↦ g⁻¹ • v
              left_inv := fun v ↦ inv_smul_smul g v
              right_inv := fun v ↦ smul_inv_smul g v }
          norm_map' := fun v ↦ by
            have h := (isometry_smul V g).dist_eq v 0
            have h0 : g • (0 : V) = 0 := ((hlin g).mk' _).map_zero
            change ‖g • v‖ = ‖v‖
            rw [h0, dist_zero_right, dist_zero_right] at h
            exact h }
      map_one' := LinearIsometryEquiv.ext fun v ↦ one_smul G v
      map_mul' := fun g₁ g₂ ↦ LinearIsometryEquiv.ext fun v ↦ mul_smul g₁ g₂ v }
  exact hilbertDistortion_orbitQuotient_le_groupContortion G ρ

private lemma groupContortion_le_of_mulEquiv {A : Type u} {B : Type v}
    [Group A] [Group B] (φ : A ≃* B) :
    groupContortion A ≤ groupContortion B := by
  refine iSup_le fun n ↦ iSup_le fun ρ ↦ ?_
  let ρB : B →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ρ.comp φ.symm.toMonoidHom
  let mA : MulAction A (EuclideanSpace ℝ (Fin n)) := repMulAction ρ
  let isoA : @IsIsometricSMul A (EuclideanSpace ℝ (Fin n)) _ mA.toSMul :=
    ⟨fun g ↦ (ρ g).isometry⟩
  let mB : MulAction B (EuclideanSpace ℝ (Fin n)) := repMulAction ρB
  let isoB : @IsIsometricSMul B (EuclideanSpace ℝ (Fin n)) _ mB.toSMul :=
    ⟨fun g ↦ (ρB g).isometry⟩
  have heq : @hilbertDistortion (MulAction.orbitRel.Quotient A (EuclideanSpace ℝ (Fin n)))
        (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace A (EuclideanSpace ℝ (Fin n))
          _ _ mA isoA) =
      @hilbertDistortion (MulAction.orbitRel.Quotient B (EuclideanSpace ℝ (Fin n)))
        (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace B (EuclideanSpace ℝ (Fin n))
          _ _ mB isoB) := by
    refine @hilbertDistortion_orbitRelQuotient_eq_of_equivariant A (EuclideanSpace ℝ (Fin n))
      B (EuclideanSpace ℝ (Fin n)) _ _ mA isoA _ _ mB isoB φ (IsometryEquiv.refl _)
      fun g v ↦ ?_
    change ρ g v = ρB (φ g) v
    simp [ρB]
  rw [heq]
  exact le_groupContortion n ρB

/-- Group isomorphisms preserve `Metric.groupContortion`. -/
theorem groupContortion_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : groupContortion G₁ = groupContortion G₂ :=
  le_antisymm (groupContortion_le_of_mulEquiv e) (groupContortion_le_of_mulEquiv e.symm)

end GroupContortionDef

/-! ### Multiplicative Quotient Distortion Bound (`thm.upsilon-bound`) -/

section UpsilonBound

private lemma semimetricDistortion_comp_le {X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (f : X → Y) (g : Y → Z) :
    semimetricDistortion (dist : X → X → ℝ) (dist : Z → Z → ℝ) (g ∘ f) ≤
      semimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) f *
      semimetricDistortion (dist : Y → Y → ℝ) (dist : Z → Z → ℝ) g := by
  by_cases hf : semimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) f = ⊤
  · have hg0 : semimetricDistortion (dist : Y → Y → ℝ) (dist : Z → Z → ℝ) g ≠ 0 :=
      (zero_lt_one.trans_le (one_le_semimetricDistortion _ _ g)).ne'
    rw [hf, ENNReal.top_mul hg0]
    exact le_top
  · by_cases hg : semimetricDistortion (dist : Y → Y → ℝ) (dist : Z → Z → ℝ) g = ⊤
    · have hf0 : semimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) f ≠ 0 :=
        (zero_lt_one.trans_le (one_le_semimetricDistortion _ _ f)).ne'
      rw [hg, ENNReal.mul_top hf0]
      exact le_top
    · have hf_att := hasSemimetricDistortion_toReal_semimetricDistortion
        (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_nonneg) hf
      have hg_att := hasSemimetricDistortion_toReal_semimetricDistortion
        (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_nonneg) hg
      have hf1 : 1 ≤ (semimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) f).toReal := by
        simpa only [ENNReal.toReal_one] using
          ENNReal.toReal_mono hf (one_le_semimetricDistortion _ _ f)
      have hg1 : 1 ≤ (semimetricDistortion (dist : Y → Y → ℝ) (dist : Z → Z → ℝ) g).toReal := by
        simpa only [ENNReal.toReal_one] using
          ENNReal.toReal_mono hg (one_le_semimetricDistortion _ _ g)
      have hcomp := hg_att.comp (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_nonneg) hf_att
      have h12 : 1 ≤ (semimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) f).toReal *
          (semimetricDistortion (dist : Y → Y → ℝ) (dist : Z → Z → ℝ) g).toReal :=
        one_le_mul_of_one_le_of_one_le hf1 hg1
      calc semimetricDistortion (dist : X → X → ℝ) (dist : Z → Z → ℝ) (g ∘ f)
          ≤ ENNReal.ofReal
              ((semimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) f).toReal *
                (semimetricDistortion (dist : Y → Y → ℝ) (dist : Z → Z → ℝ) g).toReal) :=
            semimetricDistortion_le_ofReal h12 hcomp
        _ = ENNReal.ofReal
              (semimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) f).toReal *
            ENNReal.ofReal
              (semimetricDistortion (dist : Y → Y → ℝ) (dist : Z → Z → ℝ) g).toReal :=
            ENNReal.ofReal_mul (zero_le_one.trans hf1)
        _ = semimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) f *
            semimetricDistortion (dist : Y → Y → ℝ) (dist : Z → Z → ℝ) g := by
            rw [ENNReal.ofReal_toReal hf, ENNReal.ofReal_toReal hg]

private lemma hilbertDistortion_le_semimetricDistortion_mul
    {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) :
    hilbertDistortion X ≤
      semimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) f * hilbertDistortion Y := by
  set C := semimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) f
  by_cases hC_top : C = ⊤
  · have hY_ne : hilbertDistortion Y ≠ 0 := (zero_lt_one.trans_le (one_le_hilbertDistortion Y)).ne'
    rw [hC_top, ENNReal.top_mul hY_ne]
    exact le_top
  · have hC_ne0 : C ≠ 0 :=
      (zero_lt_one.trans_le (one_le_semimetricDistortion _ _ f)).ne'
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hC_ne0) (Or.inl hC_top)]
    rw [hilbertDistortion_def]
    refine le_iInf fun H ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun h ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hC_ne0) (Or.inl hC_top), mul_comm]
    exact (hilbertDistortion_le_semimetricDistortion (h ∘ f)).trans
      (semimetricDistortion_comp_le f h)

/-- **Contortion quotient distortion bound** (`thm.upsilon-bound`): if a finite group `G` acts by
isometries on a metric space `X`, then
`c₂(X / G) ≤ groupContortion G * c₂(X)`. -/
theorem hilbertDistortion_orbitRelQuotient_le_groupContortion_mul
    (G : Type*) [Group G] [Finite G] (X : Type*) [MetricSpace X]
    [MulAction G X] [IsIsometricSMul G X] :
    hilbertDistortion (MulAction.orbitRel.Quotient G X) ≤
      groupContortion G * hilbertDistortion X := by
  classical
  by_cases hX_top : hilbertDistortion X = ⊤
  · have hG_ne0 : groupContortion G ≠ 0 :=
      (zero_lt_one.trans_le (one_le_groupContortion G)).ne'
    rw [hX_top, ENNReal.mul_top hG_ne0]
    exact le_top
  · have hclosed : ∀ x : X, IsClosed (MulAction.orbit G x) := fun x ↦
      (Set.finite_range fun g : G ↦ g • x).isClosed
    let _ : MetricSpace (MulAction.orbitRel.Quotient G X) :=
      PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit G X hclosed
    rw [hilbertDistortion_eq_iSup_finset (MulAction.orbitRel.Quotient G X)]
    refine iSup_le fun B ↦ ?_
    let _ : Fintype G := Fintype.ofFinite G
    let A : Finset X := B.attach.biUnion fun b ↦ Finset.univ.image fun g : G ↦ g • Quotient.out b.1
    have hA_inv : ∀ (g : G) (x : X), x ∈ A → g • x ∈ A := by
      intro g x hx
      rw [Finset.mem_biUnion] at hx ⊢
      rcases hx with ⟨b, hb, hxg⟩
      rw [Finset.mem_image] at hxg
      rcases hxg with ⟨h, _, rfl⟩
      exact ⟨b, hb, Finset.mem_image.mpr ⟨g * h, Finset.mem_univ _, by rw [mul_smul]⟩⟩
    let mA : MulAction G ↥A :=
      { smul := fun g x ↦ ⟨g • x.1, hA_inv g x.1 x.2⟩
        one_smul := fun ⟨x, _⟩ ↦ Subtype.ext (one_smul G x)
        mul_smul := fun g₁ g₂ ⟨x, _⟩ ↦ Subtype.ext (mul_smul g₁ g₂ x) }
    let isoA : @IsIsometricSMul G ↥A _ mA.toSMul :=
      ⟨fun g ↦ Isometry.of_dist_eq fun u v ↦ by
        change dist (g • u.1) (g • v.1) = dist u.1 v.1
        exact dist_smul g u.1 v.1⟩
    have hmem_out : ∀ b : B, Quotient.out b.1 ∈ A := by
      intro b
      rw [Finset.mem_biUnion]
      refine ⟨b, Finset.mem_attach B b, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩⟩
    let ι : B → MulAction.orbitRel.Quotient G ↥A :=
      fun b ↦ Quotient.mk (MulAction.orbitRel G ↥A) ⟨Quotient.out b.1, hmem_out b⟩
    have hι : Isometry ι := Isometry.of_dist_eq fun b₁ b₂ ↦ by
      change @PaperLib.MulAction.orbitDist G ↥A _ _ mA isoA
          (Quotient.mk (MulAction.orbitRel G ↥A) ⟨Quotient.out b₁.1, hmem_out b₁⟩)
          (Quotient.mk (MulAction.orbitRel G ↥A) ⟨Quotient.out b₂.1, hmem_out b₂⟩) =
        PaperLib.MulAction.orbitDist G b₁.1 b₂.1
      rw [PaperLib.MulAction.orbitDist_mk]
      have hsub_dist : ∀ g : G,
          @dist ↥A _
              (@HSMul.hSMul G ↥A ↥A (@instHSMul G ↥A mA.toSMul) g ⟨Quotient.out b₁.1, hmem_out b₁⟩)
              ⟨Quotient.out b₂.1, hmem_out b₂⟩ =
            dist (g • Quotient.out b₁.1) (Quotient.out b₂.1) := fun _ ↦ rfl
      simp_rw [hsub_dist]
      rw [← PaperLib.MulAction.orbitDist_mk (Quotient.out b₁.1) (Quotient.out b₂.1),
        Quotient.out_eq b₁.1, Quotient.out_eq b₂.1]
    have hB_le_A : hilbertDistortion (B : Type _) ≤
        @hilbertDistortion (MulAction.orbitRel.Quotient G ↥A)
          (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G ↥A _ _ mA isoA) :=
      @hilbertDistortion_isometry B (MulAction.orbitRel.Quotient G ↥A) _
        (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G ↥A _ _ mA isoA) ι hι
    have hA_le_X : hilbertDistortion (↥A : Type _) ≤ hilbertDistortion X :=
      hilbertDistortion_subtype_le (fun x : X ↦ x ∈ A)
    have hA_top : hilbertDistortion (↥A : Type _) ≠ ⊤ :=
      (hA_le_X.trans_lt (lt_top_iff_ne_top.mpr hX_top)).ne
    obtain ⟨H, _, _, _, φ, hφ⟩ :=
      hasSemimetricDistortion_toReal_hilbertDistortion (↥A : Type _) hA_top
    have hφ_le : semimetricDistortion (dist : ↥A → ↥A → ℝ) (dist : H → H → ℝ) φ ≤
        hilbertDistortion X := by
      have h1 : 1 ≤ (hilbertDistortion (↥A : Type _)).toReal := by
        simpa only [ENNReal.toReal_one] using
          ENNReal.toReal_mono hA_top (one_le_hilbertDistortion (↥A : Type _))
      have h2 := semimetricDistortion_le_ofReal h1 hφ
      rw [ENNReal.ofReal_toReal hA_top] at h2
      exact h2.trans hA_le_X
    obtain ⟨n, ρ, ψ, hψ_eq, hψ_le⟩ :=
      @exists_equivariant_euclidean_semimetricDistortion_le G _ _ ↥A _ _ mA isoA H _ _ φ
    let mE : MulAction G (EuclideanSpace ℝ (Fin n)) := repMulAction ρ
    let isoE : @IsIsometricSMul G (EuclideanSpace ℝ (Fin n)) _ mE.toSMul :=
      ⟨fun g ↦ (ρ g).isometry⟩
    have hψ_q := @semimetricDistortion_orbitMapQuotient_le G ↥A (EuclideanSpace ℝ (Fin n)) _ _ _
      mA mE isoA isoE ψ hψ_eq
    have hcomp := @hilbertDistortion_le_semimetricDistortion_mul
      (MulAction.orbitRel.Quotient G ↥A) (MulAction.orbitRel.Quotient G (EuclideanSpace ℝ (Fin n)))
      (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G ↥A _ _ mA isoA)
      (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G
        (EuclideanSpace ℝ (Fin n)) _ _ mE isoE)
      (@orbitMapQuotient G ↥A (EuclideanSpace ℝ (Fin n)) _ mA mE ψ hψ_eq)
    have hE_le :
        @hilbertDistortion (MulAction.orbitRel.Quotient G (EuclideanSpace ℝ (Fin n)))
          (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G (EuclideanSpace ℝ (Fin n))
            _ _ mE isoE) ≤ groupContortion G :=
      hilbertDistortion_orbitQuotient_le_groupContortion G ρ
    calc hilbertDistortion (B : Type _)
        ≤ @hilbertDistortion (MulAction.orbitRel.Quotient G ↥A)
            (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G ↥A _ _ mA isoA) := hB_le_A
      _ ≤ semimetricDistortion _ _
            (@orbitMapQuotient G ↥A (EuclideanSpace ℝ (Fin n)) _ mA mE ψ hψ_eq) *
          @hilbertDistortion (MulAction.orbitRel.Quotient G (EuclideanSpace ℝ (Fin n)))
            (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G (EuclideanSpace ℝ (Fin n))
              _ _ mE isoE) := hcomp
      _ ≤ hilbertDistortion X * groupContortion G :=
          mul_le_mul' (hψ_q.trans (hψ_le.trans hφ_le)) hE_le
      _ = groupContortion G * hilbertDistortion X := mul_comm _ _

end UpsilonBound

/-! ### Exact Contortions of Groups of Order At Most $3$ (`lem.upsilon compute`) -/

section SmallOrderContortion

/-- Any finite group of order `1` has Euclidean contortion `1`. -/
theorem groupContortion_eq_one_of_card_eq_one (G : Type*) [Group G]
    (hcard : Nat.card G = 1) :
    groupContortion G = 1 := by
  refine le_antisymm ?_ (one_le_groupContortion G)
  have _ : Subsingleton G := Nat.card_eq_one_iff_unique.mp hcard |>.1
  refine iSup₂_le fun n ρ ↦ ?_
  let m : MulAction G (EuclideanSpace ℝ (Fin n)) := repMulAction ρ
  let iso : @IsIsometricSMul G (EuclideanSpace ℝ (Fin n)) _ m.toSMul :=
    ⟨fun g ↦ (ρ g).isometry⟩
  have htriv : ∀ (g : G) (v : EuclideanSpace ℝ (Fin n)),
      @HSMul.hSMul G (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
        (@instHSMul G (EuclideanSpace ℝ (Fin n)) m.toSMul) g v = v := by
    intro g v
    rw [Subsingleton.elim g 1]
    exact one_smul G v
  have hq := @hilbertDistortion_orbitRelQuotient_trivial G (EuclideanSpace ℝ (Fin n))
    _ _ m iso htriv
  rw [hq, hilbertDistortion_hilbertSpace]

/-- Any finite group of order `2` has Euclidean contortion `ENNReal.ofReal (Real.sqrt 2)`. -/
theorem groupContortion_eq_sqrt_two_of_card_eq_two (G : Type*) [Group G] [Finite G]
    (hcard : Nat.card G = 2) :
    groupContortion G = ENNReal.ofReal (Real.sqrt 2) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hfc : Fintype.card G = 2 := by simpa [Nat.card_eq_fintype_card] using hcard
  have h1lt : 1 < Fintype.card G := by omega
  obtain ⟨σ, hσ1⟩ := Fintype.exists_ne_of_one_lt_card h1lt 1
  have hG : ∀ g : G, g = 1 ∨ g = σ := by
    intro g
    by_contra h
    push Not at h
    have hsub : ({1, σ, g} : Finset G) ⊆ Finset.univ := Finset.subset_univ _
    have hcard3 : ({1, σ, g} : Finset G).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h.2.symm]
      · simp [hσ1.symm, h.1.symm]
    have hle := Finset.card_le_card hsub
    rw [hcard3, Finset.card_univ, hfc] at hle
    omega
  have hσ2 : σ * σ = 1 := by
    rcases hG (σ * σ) with h | h
    · exact h
    · exfalso
      have := mul_left_cancel (h.trans (mul_one σ).symm)
      exact hσ1 this
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun n ρ ↦ ?_
    let m : MulAction G (EuclideanSpace ℝ (Fin n)) := repMulAction ρ
    let iso : @IsIsometricSMul G (EuclideanSpace ℝ (Fin n)) _ m.toSMul :=
      ⟨fun g ↦ (ρ g).isometry⟩
    exact @hilbertDistortion_orbitRelQuotient_neg_involution_le G _ (EuclideanSpace ℝ (Fin n))
      _ _ _ m iso (fun g ↦ (ρ g).toLinearMap.isLinear) ⟨σ, hσ2, hG⟩
  · let ρ2 : G →* (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      { toFun := fun g ↦ if g = 1 then LinearIsometryEquiv.refl ℝ _ else LinearIsometryEquiv.neg ℝ
        map_one' := by ext x i; simp
        map_mul' := fun g₁ g₂ ↦ by
          rcases hG g₁ with rfl | h1 <;> rcases hG g₂ with rfl | h2
          · simp
          · simp [h2, hσ1]
          · simp [h1, hσ1]
          · ext x i
            simp [h1, h2, hσ2, hσ1] }
    let φ : G ≃* ℤˣ :=
      { toFun := fun g ↦ if g = 1 then 1 else -1
        invFun := fun u ↦ if u = 1 then 1 else σ
        left_inv := fun g ↦ by
          rcases hG g with rfl | hg
          · simp
          · simp [hg, hσ1]
        right_inv := fun u ↦ by
          rcases Int.units_eq_one_or u with rfl | rfl
          · simp
          · simp [hσ1]
        map_mul' := fun g₁ g₂ ↦ by
          rcases hG g₁ with rfl | h1 <;> rcases hG g₂ with rfl | h2
          · simp
          · simp [h2, hσ1]
          · simp [h1, hσ1]
          · simp [h1, h2, hσ2, hσ1] }
    let m2 : MulAction G (EuclideanSpace ℝ (Fin 2)) := repMulAction ρ2
    let iso2 : @IsIsometricSMul G (EuclideanSpace ℝ (Fin 2)) _ m2.toSMul :=
      ⟨fun g ↦ (ρ2 g).isometry⟩
    have heq : @hilbertDistortion (MulAction.orbitRel.Quotient G (EuclideanSpace ℝ (Fin 2)))
          (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G (EuclideanSpace ℝ (Fin 2))
            _ _ m2 iso2) =
        hilbertDistortion (MulAction.orbitRel.Quotient ℤˣ (EuclideanSpace ℝ (Fin 2))) := by
      refine @hilbertDistortion_orbitRelQuotient_eq_of_equivariant G (EuclideanSpace ℝ (Fin 2))
        ℤˣ (EuclideanSpace ℝ (Fin 2)) _ _ m2 iso2 _ _ _ _ φ (IsometryEquiv.refl _) fun g v ↦ ?_
      rcases hG g with rfl | hg
      · change ρ2 1 v = φ 1 • v
        simp [ρ2, φ]
      · change ρ2 g v = φ g • v
        rw [hg]
        simp [ρ2, φ, hσ1, Units.neg_smul]
    rw [← hilbertDistortion_orbitRelQuotient_units_int_euclidean_two, ← heq]
    exact le_groupContortion 2 ρ2

/-- Any finite group of order `3` has Euclidean contortion `3 / 2`. -/
theorem groupContortion_eq_three_halves_of_card_eq_three (G : Type*) [Group G]
    (hcard : Nat.card G = 3) :
    groupContortion G = 3 / 2 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcyc : IsCyclic G := isCyclic_of_prime_card (p := 3) hcard
  obtain ⟨σ, hgen⟩ := IsCyclic.exists_generator (α := G)
  have hord_σ : orderOf σ = 3 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, hcard]
  have hσ3 : σ ^ 3 = 1 := hord_σ ▸ pow_orderOf_eq_one σ
  have hσ1 : σ ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord_σ
    omega
  have hσ2_ne_1 : σ ^ 2 ≠ 1 := by
    intro h2
    have hdvd : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    rw [hord_σ] at hdvd
    omega
  have hσ2_ne_σ : σ ^ 2 ≠ σ := by
    intro h2
    have hmul : σ * σ = σ * 1 := by simpa [pow_two] using h2
    exact hσ1 (mul_left_cancel hmul)
  have hG : ∀ g : G, g = 1 ∨ g = σ ∨ g = σ ^ 2 := by
    intro g
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen g)
    have hmod : σ ^ k = σ ^ (k % 3 : ℤ) := by
      have hk_eq : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
      calc σ ^ k = σ ^ (3 * (k / 3) + k % 3) := by rw [← hk_eq]
        _ = (σ ^ (3 : ℤ)) ^ (k / 3) * σ ^ (k % 3) := by rw [zpow_add, zpow_mul]
        _ = 1 ^ (k / 3) * σ ^ (k % 3) := by norm_cast; rw [hσ3]
        _ = σ ^ (k % 3) := by simp
    rw [← hk, hmod]
    have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by decide)
    have h3 : k % 3 < 3 := Int.emod_lt_of_pos k (by decide)
    interval_cases r : k % 3
    · left; simp
    · right; left; simp
    · right; right; simp
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun n ρ ↦ ?_
    let m : MulAction G (EuclideanSpace ℝ (Fin n)) := repMulAction ρ
    let iso : @IsIsometricSMul G (EuclideanSpace ℝ (Fin n)) _ m.toSMul :=
      ⟨fun g ↦ (ρ g).isometry⟩
    exact @hilbertDistortion_orbitRelQuotient_orderThree_le G _ (EuclideanSpace ℝ (Fin n))
      _ _ _ m iso (fun g ↦ (ρ g).toLinearMap.isLinear) ⟨σ, hσ3, hG⟩
  · let ω₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    have hprim : IsPrimitiveRoot ω₀ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    let ω : rootsOfUnity 3 ℂ := hprim.toRootsOfUnity
    have hω3 : ω ^ 3 = 1 := by
      apply Subtype.ext; apply Units.ext
      rw [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val]
      exact hprim.pow_eq_one
    have hω4 : ω ^ 2 * ω ^ 2 = ω := by
      calc ω ^ 2 * ω ^ 2 = ω ^ 3 * ω := by group
        _ = ω := by rw [hω3, one_mul]
    have h4 : σ ^ 2 * σ ^ 2 = σ := by
      calc σ ^ 2 * σ ^ 2 = σ ^ 3 * σ := by group
        _ = σ := by rw [hσ3, one_mul]
    have hσ_mul_σ2 : σ * σ ^ 2 = 1 := by
      calc σ * σ ^ 2 = σ ^ 3 := by group
        _ = 1 := hσ3
    have hσ2_mul_σ : σ ^ 2 * σ = 1 := by
      calc σ ^ 2 * σ = σ ^ 3 := by group
        _ = 1 := hσ3
    have hω_mul_ω2 : ω * ω ^ 2 = 1 := by
      calc ω * ω ^ 2 = ω ^ 3 := by group
        _ = 1 := hω3
    have hω2_mul_ω : ω ^ 2 * ω = 1 := by
      calc ω ^ 2 * ω = ω ^ 3 := by group
        _ = 1 := hω3
    let φ : G ≃* rootsOfUnity 3 ℂ :=
      { toFun := fun g ↦ if g = 1 then 1 else if g = σ then ω else ω ^ 2
        invFun := fun ζ ↦ if ζ = 1 then 1 else if ζ = ω then σ else σ ^ 2
        left_inv := fun g ↦ by
          rcases hG g with rfl | hg | hg
          · simp
          · simp [hg, hσ1, show ω ≠ 1 by
              intro h
              have h1 := congrArg (fun x : rootsOfUnity 3 ℂ ↦ ((x : ℂˣ) : ℂ)) h
              have := hprim.ne_one (by decide)
              exact this (by simpa [ω] using h1)]
          · have hω2_ne_1 : ω ^ 2 ≠ 1 := by
              intro h
              have h1 := congrArg (fun x : rootsOfUnity 3 ℂ ↦ ((x : ℂˣ) : ℂ)) h
              rw [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val] at h1
              have hdiv : 3 ∣ 2 := hprim.dvd_of_pow_eq_one 2 (by simpa [ω] using h1)
              omega
            have hω2_ne_ω : ω ^ 2 ≠ ω := by
              intro h
              have hmul : ω * ω = ω * 1 := by simpa [pow_two] using h
              have hω1 : ω = 1 := mul_left_cancel hmul
              have h1 := congrArg (fun x : rootsOfUnity 3 ℂ ↦ ((x : ℂˣ) : ℂ)) hω1
              exact hprim.ne_one (by decide) (by simpa [ω] using h1)
            simp [hg, hσ2_ne_1, hσ2_ne_σ, hω2_ne_1, hω2_ne_ω]
        right_inv := fun ζ ↦ by
          have hζ_pow : ((ζ : ℂˣ) : ℂ) ^ 3 = 1 := by
            have hmem : (ζ : ℂˣ) ^ 3 = 1 := (mem_rootsOfUnity 3 (ζ : ℂˣ)).mp ζ.2
            simpa using congrArg (fun x : ℂˣ ↦ (x : ℂ)) hmem
          obtain ⟨j, hj_lt, hj_eq⟩ := hprim.eq_pow_of_pow_eq_one hζ_pow
          interval_cases j
          · have hζ1 : ζ = 1 := Subtype.ext (Units.ext (by simpa using hj_eq.symm))
            simp [hζ1]
          · have hζω : ζ = ω := Subtype.ext (Units.ext (by simpa [ω] using hj_eq.symm))
            have hω1 : ω ≠ 1 := by
              intro h
              have h1 := congrArg (fun x : rootsOfUnity 3 ℂ ↦ ((x : ℂˣ) : ℂ)) h
              exact hprim.ne_one (by decide) (by simpa [ω] using h1)
            simp [hζω, hω1, hσ1]
          · have hζω2 : ζ = ω ^ 2 := by
              apply Subtype.ext; apply Units.ext
              rw [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val]
              exact hj_eq.symm
            have hω2_ne_1 : ω ^ 2 ≠ 1 := by
              intro h
              have h1 := congrArg (fun x : rootsOfUnity 3 ℂ ↦ ((x : ℂˣ) : ℂ)) h
              rw [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val] at h1
              have hdiv : 3 ∣ 2 := hprim.dvd_of_pow_eq_one 2 (by simpa [ω] using h1)
              omega
            have hω2_ne_ω : ω ^ 2 ≠ ω := by
              intro h
              have hmul : ω * ω = ω * 1 := by simpa [pow_two] using h
              have hω1 : ω = 1 := mul_left_cancel hmul
              have h1 := congrArg (fun x : rootsOfUnity 3 ℂ ↦ ((x : ℂˣ) : ℂ)) hω1
              exact hprim.ne_one (by decide) (by simpa [ω] using h1)
            simp [hζω2, hω2_ne_1, hω2_ne_ω, hσ2_ne_1, hσ2_ne_σ]
        map_mul' := fun g₁ g₂ ↦ by
          rcases hG g₁ with rfl | rfl | rfl <;> rcases hG g₂ with rfl | rfl | rfl
          · simp
          · simp [hσ1]
          · simp [hσ2_ne_1, hσ2_ne_σ]
          · simp [hσ1]
          · rw [← pow_two, ite_eq_right hσ2_ne_1, ite_eq_right hσ2_ne_σ, ite_eq_right hσ1,
              ite_eq_left rfl, pow_two]
          · rw [hσ_mul_σ2, ite_eq_left rfl, ite_eq_right hσ1, ite_eq_left rfl,
              ite_eq_right hσ2_ne_1, ite_eq_right hσ2_ne_σ, hω_mul_ω2]
          · simp [hσ2_ne_1, hσ2_ne_σ]
          · rw [hσ2_mul_σ, ite_eq_left rfl, ite_eq_right hσ2_ne_1, ite_eq_right hσ2_ne_σ,
              ite_eq_right hσ1, ite_eq_left rfl, hω2_mul_ω]
          · rw [h4, ite_eq_right hσ1, ite_eq_left rfl, ite_eq_right hσ2_ne_1,
              ite_eq_right hσ2_ne_σ, hω4] }
    let eC := Complex.orthonormalBasisOneI.repr
    let mulC : rootsOfUnity 3 ℂ →* (ℂ ≃ₗᵢ[ℝ] ℂ) :=
      { toFun := fun ζ ↦
          { toLinearEquiv :=
              { toFun := fun z ↦ ((ζ : ℂˣ) : ℂ) * z
                map_add' := fun z₁ z₂ ↦ mul_add _ z₁ z₂
                map_smul' := fun r z ↦ by
                  change ((ζ : ℂˣ) : ℂ) * ((r : ℂ) * z) = (r : ℂ) * (((ζ : ℂˣ) : ℂ) * z)
                  ring
                invFun := fun z ↦ (((ζ⁻¹ : rootsOfUnity 3 ℂ) : ℂˣ) : ℂ) * z
                left_inv := fun z ↦ by
                  dsimp only
                  rw [← mul_assoc, ← Units.val_mul]
                  have : (ζ⁻¹ : rootsOfUnity 3 ℂ).1 * ζ.1 = 1 := by exact_mod_cast inv_mul_cancel ζ
                  rw [this, Units.val_one, one_mul]
                right_inv := fun z ↦ by
                  dsimp only
                  rw [← mul_assoc, ← Units.val_mul]
                  have : ζ.1 * (ζ⁻¹ : rootsOfUnity 3 ℂ).1 = 1 := by exact_mod_cast mul_inv_cancel ζ
                  rw [this, Units.val_one, one_mul] }
            norm_map' := fun z ↦ by
              have hζ_norm : ‖((ζ : ℂˣ) : ℂ)‖ = 1 := by
                have hζ_pow : ((ζ : ℂˣ) : ℂ) ^ 3 = 1 := by
                  have hmem : (ζ : ℂˣ) ^ 3 = 1 := (mem_rootsOfUnity 3 (ζ : ℂˣ)).mp ζ.2
                  simpa using congrArg (fun x : ℂˣ ↦ (x : ℂ)) hmem
                have h1 : ‖((ζ : ℂˣ) : ℂ)‖ ^ 3 = 1 ^ 3 := by
                  rw [← norm_pow, hζ_pow, norm_one, one_pow]
                exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide)).mp h1
              change ‖((ζ : ℂˣ) : ℂ) * z‖ = ‖z‖
              rw [norm_mul, hζ_norm, one_mul] }
        map_one' := LinearIsometryEquiv.ext fun z ↦ by simp
        map_mul' := fun ζ₁ ζ₂ ↦ LinearIsometryEquiv.ext fun z ↦ by
          change (((ζ₁ * ζ₂ : rootsOfUnity 3 ℂ) : ℂˣ) : ℂ) * z =
            ((ζ₁ : ℂˣ) : ℂ) * (((ζ₂ : ℂˣ) : ℂ) * z)
          push_cast
          ring }
    let ρ3 : G →* (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      { toFun := fun g ↦ (eC.symm.trans (mulC (φ g))).trans eC
        map_one' := by ext v i; simp
        map_mul' := fun g₁ g₂ ↦ by ext v i; simp [map_mul] }
    let m3 : MulAction G (EuclideanSpace ℝ (Fin 2)) := repMulAction ρ3
    let iso3 : @IsIsometricSMul G (EuclideanSpace ℝ (Fin 2)) _ m3.toSMul :=
      ⟨fun g ↦ (ρ3 g).isometry⟩
    have heq :
        hilbertDistortion (MulAction.orbitRel.Quotient (rootsOfUnity 3 ℂ) ℂ) =
          @hilbertDistortion (MulAction.orbitRel.Quotient G (EuclideanSpace ℝ (Fin 2)))
            (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G (EuclideanSpace ℝ (Fin 2))
              _ _ m3 iso3) := by
      refine @hilbertDistortion_orbitRelQuotient_eq_of_equivariant (rootsOfUnity 3 ℂ) ℂ
        G (EuclideanSpace ℝ (Fin 2)) _ _ _ _ _ _ m3 iso3 φ.symm eC.toIsometryEquiv fun ζ z ↦ ?_
      change eC (((ζ : ℂˣ) : ℂ) * z) = ρ3 (φ.symm ζ) (eC z)
      simp only [ρ3, MonoidHom.coe_mk, OneHom.coe_mk, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.symm_apply_apply, φ.apply_symm_apply]
      rfl
    rw [← hilbertDistortion_orbitRelQuotient_rootsOfUnity_three_complex, heq]
    exact le_groupContortion 2 ρ3

/-- Combined evaluation of `Metric.groupContortion` for finite groups of order at most `3`
(`lem.upsilon compute`). -/
theorem groupContortion_of_card_le_three (G : Type*) [Group G] [Finite G]
    (_hcard : Nat.card G ≤ 3) :
    (Nat.card G = 1 → groupContortion G = 1) ∧
    (Nat.card G = 2 → groupContortion G = ENNReal.ofReal (Real.sqrt 2)) ∧
    (Nat.card G = 3 → groupContortion G = 3 / 2) :=
  ⟨groupContortion_eq_one_of_card_eq_one G,
   groupContortion_eq_sqrt_two_of_card_eq_two G,
   groupContortion_eq_three_halves_of_card_eq_three G⟩

end SmallOrderContortion

/-! ### Normal Subgroups, Quotients, and Subnormal Series (`thm.upsilon subnormal`) -/

section SubnormalContortion

/-- For any normal subgroup `N` of a finite group `G`,
`groupContortion (G ⧸ N) ≤ groupContortion G`. -/
theorem groupContortion_quotient_le (G : Type*) [Group G]
    (N : Subgroup G) [N.Normal] :
    groupContortion (G ⧸ N) ≤ groupContortion G := by
  refine iSup₂_le fun n ρ ↦ ?_
  let ρG : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ρ.comp (QuotientGroup.mk' N)
  let mQ : MulAction (G ⧸ N) (EuclideanSpace ℝ (Fin n)) := repMulAction ρ
  let isoQ : @IsIsometricSMul (G ⧸ N) (EuclideanSpace ℝ (Fin n)) _ mQ.toSMul :=
    ⟨fun q ↦ (ρ q).isometry⟩
  let mG : MulAction G (EuclideanSpace ℝ (Fin n)) := repMulAction ρG
  let isoG : @IsIsometricSMul G (EuclideanSpace ℝ (Fin n)) _ mG.toSMul :=
    ⟨fun g ↦ (ρG g).isometry⟩
  let e : @MulAction.orbitRel.Quotient (G ⧸ N) (EuclideanSpace ℝ (Fin n)) _ mQ ≃ᵢ
      @MulAction.orbitRel.Quotient G (EuclideanSpace ℝ (Fin n)) _ mG :=
    { toEquiv :=
        { toFun := Quotient.lift
            (s := @MulAction.orbitRel (G ⧸ N) (EuclideanSpace ℝ (Fin n)) _ mQ)
            (Quotient.mk (@MulAction.orbitRel G (EuclideanSpace ℝ (Fin n)) _ mG))
            fun x y h ↦ by
              rcases h with ⟨q, hq⟩
              refine QuotientGroup.induction_on q (fun g hg ↦ ?_) hq
              exact Quotient.sound (s := @MulAction.orbitRel G (EuclideanSpace ℝ (Fin n)) _ mG)
                ⟨g, hg⟩
          invFun := Quotient.lift (s := @MulAction.orbitRel G (EuclideanSpace ℝ (Fin n)) _ mG)
            (Quotient.mk (@MulAction.orbitRel (G ⧸ N) (EuclideanSpace ℝ (Fin n)) _ mQ))
            fun x y h ↦ by
              rcases h with ⟨g, hg⟩
              exact Quotient.sound
                (s := @MulAction.orbitRel (G ⧸ N) (EuclideanSpace ℝ (Fin n)) _ mQ)
                ⟨QuotientGroup.mk g, hg⟩
          left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
          right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
      isometry_toFun := Isometry.of_dist_eq fun q₁ q₂ ↦ by
        refine Quotient.inductionOn₂ q₁ q₂ fun x y ↦ ?_
        change @PaperLib.MulAction.orbitDist G (EuclideanSpace ℝ (Fin n)) _ _ mG isoG
            (Quotient.mk (@MulAction.orbitRel G _ _ mG) x)
            (Quotient.mk (@MulAction.orbitRel G _ _ mG) y) =
          @PaperLib.MulAction.orbitDist (G ⧸ N) (EuclideanSpace ℝ (Fin n)) _ _ mQ isoQ
            (Quotient.mk (@MulAction.orbitRel (G ⧸ N) _ _ mQ) x)
            (Quotient.mk (@MulAction.orbitRel (G ⧸ N) _ _ mQ) y)
        rw [@PaperLib.MulAction.orbitDist_mk G _ _ _ mG isoG,
          @PaperLib.MulAction.orbitDist_mk (G ⧸ N) _ _ _ mQ isoQ]
        have hfun : (fun q : G ⧸ N ↦ dist (ρ q x) y) ∘ (QuotientGroup.mk : G → G ⧸ N) =
            fun g : G ↦ dist (ρG g x) y := rfl
        change sInf (Set.range fun g : G ↦ dist (ρG g x) y) =
          sInf (Set.range fun q : G ⧸ N ↦ dist (ρ q x) y)
        rw [← hfun, Set.range_comp, QuotientGroup.mk_surjective.range_eq, Set.image_univ] }
  have heq : @hilbertDistortion
        (@MulAction.orbitRel.Quotient (G ⧸ N) (EuclideanSpace ℝ (Fin n)) _ mQ)
        (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace (G ⧸ N)
          (EuclideanSpace ℝ (Fin n)) _ _ mQ isoQ) =
      @hilbertDistortion (@MulAction.orbitRel.Quotient G (EuclideanSpace ℝ (Fin n)) _ mG)
        (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G (EuclideanSpace ℝ (Fin n))
          _ _ mG isoG) :=
    @hilbertDistortion_eq_of_isometryEquiv _ _
      (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace (G ⧸ N) (EuclideanSpace ℝ (Fin n))
        _ _ mQ isoQ)
      (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace G (EuclideanSpace ℝ (Fin n))
        _ _ mG isoG) e
  rw [heq]
  exact le_groupContortion n ρG

private lemma hilbertDistortion_orbitRelQuotient_le_quotient_mul_subgroup
    (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MulAction G E] [IsIsometricSMul G E]
    (hlin : ∀ g : G, IsLinearMap ℝ fun v : E ↦ g • v) :
    hilbertDistortion (MulAction.orbitRel.Quotient G E) ≤
      groupContortion (G ⧸ N) * groupContortion N := by
  have hclosed : ∀ x : E, IsClosed (MulAction.orbit (↥N) x) := fun x ↦
    (Set.finite_range fun g : N ↦ g • x).isClosed
  let mMet : MetricSpace (MulAction.orbitRel.Quotient (↥N) E) :=
    PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit (↥N) E hclosed
  have h1 : hilbertDistortion (MulAction.orbitRel.Quotient G E) =
      hilbertDistortion
        (MulAction.orbitRel.Quotient (G ⧸ N) (MulAction.orbitRel.Quotient (↥N) E)) :=
    (hilbertDistortion_orbitRelQuotient_quotientGroup G N E).symm
  have h2 :
      @hilbertDistortion
        (MulAction.orbitRel.Quotient (G ⧸ N) (MulAction.orbitRel.Quotient (↥N) E))
        (@PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace (G ⧸ N)
          (MulAction.orbitRel.Quotient (↥N) E) _ mMet.toPseudoMetricSpace _ _) ≤
      groupContortion (G ⧸ N) *
        @hilbertDistortion (MulAction.orbitRel.Quotient (↥N) E) mMet.toPseudoMetricSpace :=
    @hilbertDistortion_orbitRelQuotient_le_groupContortion_mul (G ⧸ N) _ _
      (MulAction.orbitRel.Quotient (↥N) E) mMet _ _
  have h3 : hilbertDistortion (MulAction.orbitRel.Quotient (↥N) E) ≤ groupContortion N :=
    hilbertDistortion_orbitRelQuotient_le_groupContortion_of_linear N E fun n ↦ hlin (n : G)
  calc hilbertDistortion (MulAction.orbitRel.Quotient G E)
      = hilbertDistortion
          (MulAction.orbitRel.Quotient (G ⧸ N) (MulAction.orbitRel.Quotient (↥N) E)) := h1
    _ ≤ groupContortion (G ⧸ N) * hilbertDistortion (MulAction.orbitRel.Quotient (↥N) E) := h2
    _ ≤ groupContortion (G ⧸ N) * groupContortion N :=
        mul_le_mul_of_nonneg_left h3 bot_le

/-- For any normal subgroup `N` of a finite group `G`,
`groupContortion G ≤ groupContortion (G ⧸ N) * groupContortion N`. -/
theorem groupContortion_le_quotient_mul_subgroup (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    groupContortion G ≤ groupContortion (G ⧸ N) * groupContortion N := by
  refine iSup₂_le fun n ρ ↦ ?_
  let _ : MulAction G (EuclideanSpace ℝ (Fin n)) := repMulAction ρ
  let _ : IsIsometricSMul G (EuclideanSpace ℝ (Fin n)) := ⟨fun g ↦ (ρ g).isometry⟩
  exact hilbertDistortion_orbitRelQuotient_le_quotient_mul_subgroup G N
    (EuclideanSpace ℝ (Fin n)) fun g ↦ (ρ g).toLinearMap.isLinear

private lemma groupContortion_le_prod_subnormal_aux {G : Type*} [Group G] [Finite G] :
    ∀ (r : ℕ) (H : Fin (r + 1) → Subgroup G),
      H 0 = ⊥ →
      (∀ i : Fin r, H i.castSucc ≤ H i.succ) →
      ∀ (hnorm : ∀ i : Fin r, ((H i.castSucc).subgroupOf (H i.succ)).Normal),
      groupContortion ↥(H (Fin.last r)) ≤
        ∏ i : Fin r,
          let _ : ((H i.castSucc).subgroupOf (H i.succ)).Normal := hnorm i
          @groupContortion (↥(H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ)) _ := by
  intro r
  induction r with
  | zero =>
    intro H hbot _ _
    have _ : Unique ↥(⊥ : Subgroup G) :=
      ⟨⟨⟨1, Subgroup.one_mem _⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (Subgroup.mem_bot.mp hx)⟩
    have hcard : Nat.card ↥(H (Fin.last 0)) = 1 := by
      have h0 : H (Fin.last 0) = ⊥ := hbot
      rw [h0, Nat.card_unique]
    rw [groupContortion_eq_one_of_card_eq_one _ hcard, Finset.univ_eq_empty, Finset.prod_empty]
  | succ r ih =>
    intro H hbot hle hnorm
    let K := H (Fin.last (r + 1))
    let K' := H (Fin.last r).castSucc
    let H' : Fin (r + 1) → Subgroup G := fun j ↦ H j.castSucc
    have hbot' : H' 0 = ⊥ := hbot
    have hle' : ∀ i : Fin r, H' i.castSucc ≤ H' i.succ := fun i ↦ hle i.castSucc
    have hnorm' : ∀ i : Fin r, ((H' i.castSucc).subgroupOf (H' i.succ)).Normal :=
      fun i ↦ hnorm i.castSucc
    have hIH := ih H' hbot' hle' hnorm'
    let N : Subgroup ↥K := K'.subgroupOf K
    have hN_norm : N.Normal := hnorm (Fin.last r)
    have hstep : groupContortion ↥K ≤ groupContortion (↥K ⧸ N) * groupContortion ↥N :=
      @groupContortion_le_quotient_mul_subgroup ↥K _ _ N hN_norm
    have hN_eq : groupContortion ↥N = groupContortion ↥K' :=
      groupContortion_congr (K'.subgroupOfEquivOfLe (hle (Fin.last r)))
    rw [hN_eq] at hstep
    have hprod_split :
        (∏ i : Fin (r + 1),
            let _ := hnorm i
            @groupContortion (↥(H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ)) _) =
          (∏ i : Fin r,
            let _ := hnorm' i
            @groupContortion (↥(H' i.succ) ⧸ (H' i.castSucc).subgroupOf (H' i.succ)) _) *
            (@groupContortion (↥K ⧸ N) _) := by
      rw [Fin.prod_univ_castSucc]
      rfl
    calc groupContortion ↥(H (Fin.last (r + 1)))
        = groupContortion ↥K := rfl
      _ ≤ groupContortion (↥K ⧸ N) * groupContortion ↥K' := hstep
      _ = groupContortion ↥K' * groupContortion (↥K ⧸ N) := mul_comm _ _
      _ ≤ (∏ i : Fin r,
              let _ := hnorm' i
              @groupContortion (↥(H' i.succ) ⧸ (H' i.castSucc).subgroupOf (H' i.succ)) _) *
            groupContortion (↥K ⧸ N) :=
            mul_le_mul_of_nonneg_right hIH bot_le
      _ = _ := hprod_split.symm

/-- **Subnormal series contortion bound** (`thm.upsilon subnormal`): for any subnormal series
`⊥ = H 0 ◁ H 1 ◁ ⋯ ◁ H r = ⊤` of a finite group `G`,
`groupContortion G ≤ ∏ i : Fin r, groupContortion (H (i + 1) ⧸ H i)`. -/
theorem groupContortion_le_prod_subnormal {G : Type*} [Group G] [Finite G]
    {r : ℕ} (H : Fin (r + 1) → Subgroup G)
    (hbot : H 0 = ⊥) (htop : H (Fin.last r) = ⊤)
    (hle : ∀ i : Fin r, H i.castSucc ≤ H i.succ)
    (hnorm : ∀ i : Fin r, ((H i.castSucc).subgroupOf (H i.succ)).Normal) :
    groupContortion G ≤
      ∏ i : Fin r,
        let _ : ((H i.castSucc).subgroupOf (H i.succ)).Normal := hnorm i
        @groupContortion (↥(H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ)) _ := by
  have heq : groupContortion G = groupContortion ↥(H (Fin.last r)) := by
    rw [htop]
    exact groupContortion_congr Subgroup.topEquiv.symm
  rw [heq]
  exact groupContortion_le_prod_subnormal_aux r H hbot hle hnorm

end SubnormalContortion

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `groupContortion (Multiplicative (ZMod 2)) = ENNReal.ofReal (Real.sqrt 2)`. -/
theorem groupContortion_multiplicative_zmod_two :
    groupContortion (Multiplicative (ZMod 2)) = ENNReal.ofReal (Real.sqrt 2) :=
  groupContortion_eq_sqrt_two_of_card_eq_two (Multiplicative (ZMod 2)) (by simp)

/-- Negative sharpness witness: `Multiplicative (ZMod 2)` has Euclidean contortion strictly
greater than `1`. -/
theorem one_lt_groupContortion_multiplicative_zmod_two :
    1 < groupContortion (Multiplicative (ZMod 2)) := by
  rw [groupContortion_multiplicative_zmod_two, ENNReal.one_lt_ofReal]
  exact (Real.lt_sqrt_of_sq_lt (by norm_num))

/-- Positive witness: `groupContortion (Multiplicative (ZMod 3)) = 3 / 2`. -/
theorem groupContortion_multiplicative_zmod_three :
    groupContortion (Multiplicative (ZMod 3)) = 3 / 2 :=
  groupContortion_eq_three_halves_of_card_eq_three (Multiplicative (ZMod 3)) (by simp)

/-- Positive witness: `groupContortion ℤˣ = ENNReal.ofReal (Real.sqrt 2)`. -/
theorem groupContortion_units_int :
    groupContortion ℤˣ = ENNReal.ofReal (Real.sqrt 2) := by
  have hcard : Nat.card ℤˣ = 2 := by
    let e : ℤˣ ≃ Bool :=
      { toFun := fun u ↦ (u : ℤ) == 1
        invFun := fun b ↦ cond b 1 (-1)
        left_inv := fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
        right_inv := fun b ↦ by cases b <;> decide }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  exact groupContortion_eq_sqrt_two_of_card_eq_two ℤˣ hcard

end Witnesses

end Metric
