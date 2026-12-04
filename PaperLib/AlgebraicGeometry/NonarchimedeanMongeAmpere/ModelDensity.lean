module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.Basic
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.Induced
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetric.ModelFunction

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelBlowup.Evaluation
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelBlowup.IdealGluing
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelBlowup.Localization
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelLattice
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelMetricExistence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.NagataModel
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Gubler's Model-Function Density Theorem

This module proves Gubler's model-function density theorem: for a proper variety `X` over a
nontrivially valued ultrametric field `K` with compact Berkovich analytification `X^{\mathrm{an}}`,
the `ℚ`-model functions `modelFunctions K X` are uniformly dense in `C(X^{\mathrm{an}}, ℝ)`.

## Structure

1. **Finite-type ideal sheaf extension (`exists_fg_idealSheaf_le_and_ideal_eq`)**:
   On a quasi-compact scheme `𝒳` whose affine opens are closed under binary intersection, any
   finitely generated ideal `I₀ ≤ 𝒥(𝒱)` on an affine open `𝒱 ⊆ 𝒳` extends to a global finite-type
   ideal sheaf `ℐ ≤ 𝒥` with `ℐ(𝒱) = I₀`. This is proved by inductively extending compatible
   finitely generated ideals across a finite affine cover of `𝒳`, clearing overlap denominators on
   basic opens and checking equality on overlaps by a partition of unity.
2. **Point separation (`exists_modelFunction_ne`)**:
   Using a proper flat `K°`-model `(𝒳, j)` from `NagataModel`, two distinct points
   `p ≠ q ∈ X^{\mathrm{an}}` are separated by a model function constructed via
   `exists_modelFunction_of_idealSheaf`:
   - If `reductionCenter h𝒳 p ≠ reductionCenter h𝒳 q`, we separate via an affine neighborhood
     of one center disjoint from the closure of the other and the vanishing ideal sheaf.
   - If `reductionCenter h𝒳 p = reductionCenter h𝒳 q`, we separate on an affine open `𝒱`
     containing the common center by lifting a section with distinct evaluation seminorms and
     blowing up an ideal `⟨g, ϖ^N⟩` extended across `𝒳`.
3. **Stone–Weierstrass density (`gubler_model_function_density_proof`)**:
   Combining the `ℚ`-vector lattice structure of `modelFunctions K X` from `ModelLattice`,
   additive constants from `add_const_rat_mul_log_norm_mem_modelFunctions`, and point separation,
   the closure `L = closure (modelFunctions K X)` is a closed sublattice of `C(X^{\mathrm{an}}, ℝ)`
   strongly separating points, so `ContinuousMap.sublattice_closure_eq_top` gives
   `closure (modelFunctions K X) = ⊤`.

## Main declarations

- `AlgebraicGeometry.exists_fg_idealSheaf_le_and_ideal_eq`: finite-type ideal sheaf extension from
  an affine open across a quasi-compact scheme whose affine opens are closed under intersection.
- `AlgebraicGeometry.exists_evalNorm_ne_of_mem_affineOpen`: two distinct Berkovich points over a
  common affine open `U` have distinct evaluation seminorms on some regular function `f ∈ Γ(X, U)`.
- `AlgebraicGeometry.exists_modelFunction_ne`: separation of distinct points of `X^{\mathrm{an}}`
  by `ℚ`-model functions on a proper variety `X` over `K`.
- `AlgebraicGeometry.gubler_model_function_density_proof`: pure-proof under standard Lean axioms
  of Gubler's density
  theorem (`Dense (modelFunctions K X)`).
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped Topology

namespace AlgebraicGeometry

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]

/-! ### Section 1: Finite-Type Ideal Sheaf Extension -/

section IdealSheafExtension

/-- Partition-of-unity criterion on an affine open `W`: if `W ≤ ⨆ r, D(s r)` for finitely many
`s r ∈ Γ(𝒳, W)` and `P` maps into `Q` on every basic open `D(s r)`, then `P ≤ Q`. -/
private lemma ideal_le_of_map_basicOpen_le {𝒳 : Scheme.{u}} (W : 𝒳.affineOpens)
    (P Q : Ideal Γ(𝒳, W.1)) {ι : Type*} (s : ι → Γ(𝒳, W.1))
    (hcov : W.1 ≤ ⨆ r : ι, 𝒳.basicOpen (s r))
    (hle : ∀ r : ι,
      P.map (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le (s r))).op).hom ≤
        Q.map (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le (s r))).op).hom) :
    P ≤ Q := by
  have hspan_top : Ideal.span (Set.range s) = ⊤ := by
    rw [← W.2.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨r, hr⟩ := Opens.mem_iSup.mp (hcov hx)
    exact Opens.mem_iSup.mpr ⟨⟨s r, ⟨r, rfl⟩⟩, hr⟩
  intro x hxP
  have hpow : ∀ r : ι, ∃ n : ℕ, s r ^ n * x ∈ Q := by
    intro r
    let res := 𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le (s r))).op
    let : Algebra Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (s r)) := res.hom.toAlgebra
    have : IsLocalization.Away (s r) Γ(𝒳, 𝒳.basicOpen (s r)) :=
      W.2.isLocalization_basicOpen (s r)
    have hx_map : algebraMap Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (s r)) x ∈
        Q.map (algebraMap Γ(𝒳, W.1) Γ(𝒳, 𝒳.basicOpen (s r))) :=
      hle r (Ideal.mem_map_of_mem _ hxP)
    obtain ⟨_, ⟨n, rfl⟩, hmul⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (s r))
        Γ(𝒳, 𝒳.basicOpen (s r)) Q x).mp hx_map
    exact ⟨n, hmul⟩
  choose n hn using hpow
  let K : Ideal Γ(𝒳, W.1) := Ideal.span (Set.range fun r : ι ↦ s r ^ n r)
  have hK_top : K = ⊤ := by
    rw [← Ideal.radical_eq_top, eq_top_iff, ← hspan_top, Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    exact ⟨n r, Ideal.subset_span ⟨r, rfl⟩⟩
  have hK_le : K ≤ Q.colon ({x} : Set Γ(𝒳, W.1)) := by
    rw [Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton]
    simpa [smul_eq_mul] using hn r
  have h1 : (1 : Γ(𝒳, W.1)) ∈ Q.colon ({x} : Set Γ(𝒳, W.1)) :=
    hK_le (hK_top.symm ▸ Submodule.mem_top)
  rw [Submodule.mem_colon_singleton] at h1
  simpa [smul_eq_mul] using h1

/-- Single-step extension of a compatible finite family of finitely generated ideals inside `𝒥` to
one additional affine open `V`. -/
private lemma extend_compatible_ideals_step {𝒳 : Scheme.{u}}
    (hinf : ∀ U V : 𝒳.affineOpens, IsAffineOpen (U.1 ⊓ V.1))
    (𝒥 : 𝒳.IdealSheafData) {k : ℕ} (𝒰 : Fin k → 𝒳.affineOpens)
    (I : ∀ i : Fin k, Ideal Γ(𝒳, (𝒰 i).1))
    (hfg : ∀ i, (I i).FG) (hle : ∀ i, I i ≤ 𝒥.ideal (𝒰 i))
    (hcompat : ∀ (i j : Fin k) (W : 𝒳.affineOpens) (hWi : W.1 ≤ (𝒰 i).1) (hWj : W.1 ≤ (𝒰 j).1),
      (I i).map (𝒳.presheaf.map (homOfLE hWi).op).hom =
        (I j).map (𝒳.presheaf.map (homOfLE hWj).op).hom)
    (V : 𝒳.affineOpens) :
    ∃ I_V : Ideal Γ(𝒳, V.1),
      I_V.FG ∧ I_V ≤ 𝒥.ideal V ∧
        ∀ (i : Fin k) (W : 𝒳.affineOpens) (hWi : W.1 ≤ (𝒰 i).1) (hWV : W.1 ≤ V.1),
          (I i).map (𝒳.presheaf.map (homOfLE hWi).op).hom =
            I_V.map (𝒳.presheaf.map (homOfLE hWV).op).hom := by
  classical
  -- Step 1: Cover each affine intersection `(𝒰 i).1 ⊓ V.1` by finitely many basic opens `D(t)`.
  have hcov_i : ∀ i : Fin k, ∃ F : Finset Γ(𝒳, V.1),
      (∀ t ∈ F, 𝒳.basicOpen t ≤ (𝒰 i).1 ⊓ V.1) ∧
        ((𝒰 i).1 ⊓ V.1 : 𝒳.Opens) ≤ ⨆ t ∈ F, 𝒳.basicOpen t := by
    intro i
    let Wi : 𝒳.affineOpens := ⟨(𝒰 i).1 ⊓ V.1, hinf (𝒰 i) V⟩
    have hpt : ∀ x : Wi.1, ∃ t : Γ(𝒳, V.1), 𝒳.basicOpen t ≤ Wi.1 ∧ x.1 ∈ 𝒳.basicOpen t :=
      fun x ↦ V.2.exists_basicOpen_le x x.2.2
    choose f₀ hf₀_le hx₀ using hpt
    obtain ⟨F0, hF0⟩ := Wi.2.isCompact.elim_finite_subcover
      (fun x : Wi.1 ↦ (𝒳.basicOpen (f₀ x) : Set 𝒳))
      (fun x ↦ (𝒳.basicOpen (f₀ x)).isOpen)
      (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hx₀ ⟨y, hy⟩⟩)
    refine ⟨F0.image f₀, ?_, ?_⟩
    · intro t ht
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
      exact hf₀_le x
    · intro y hy
      obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF0 hy)
      exact Opens.mem_iSup.mpr ⟨f₀ x, Opens.mem_iSup.mpr ⟨Finset.mem_image_of_mem f₀ hxF, hyx⟩⟩
  choose F hF_le hF_cov using hcov_i
  let R := Σ i : Fin k, {t : Γ(𝒳, V.1) // t ∈ F i}
  let idx : R → Fin k := fun r ↦ r.1
  let t : R → Γ(𝒳, V.1) := fun r ↦ r.2.1
  have ht_U : ∀ r : R, 𝒳.basicOpen (t r) ≤ (𝒰 (idx r)).1 :=
    fun r ↦ (hF_le r.1 r.2.1 r.2.2).trans inf_le_left
  have ht_V : ∀ r : R, 𝒳.basicOpen (t r) ≤ V.1 := fun r ↦ 𝒳.basicOpen_le (t r)
  let ρV : ∀ r : R, Γ(𝒳, V.1) ⟶ Γ(𝒳, 𝒳.basicOpen (t r)) :=
    fun r ↦ 𝒳.presheaf.map (homOfLE (ht_V r)).op
  let ρU : ∀ r : R, Γ(𝒳, (𝒰 (idx r)).1) ⟶ Γ(𝒳, 𝒳.basicOpen (t r)) :=
    fun r ↦ 𝒳.presheaf.map (homOfLE (ht_U r)).op
  let J : ∀ r : R, Ideal Γ(𝒳, 𝒳.basicOpen (t r)) := fun r ↦ (I (idx r)).map (ρU r).hom
  -- Step 2: Lift finite generating sets of `J r` to `Finset`s `A r ⊆ 𝒥.ideal V`.
  have hlift : ∀ r : R, ∃ A : Finset Γ(𝒳, V.1),
      (∀ x ∈ A, x ∈ 𝒥.ideal V) ∧ (Ideal.span (A : Set Γ(𝒳, V.1))).map (ρV r).hom = J r := by
    intro r
    let : Algebra Γ(𝒳, V.1) Γ(𝒳, 𝒳.basicOpen (t r)) := (ρV r).hom.toAlgebra
    have : IsLocalization.Away (t r) Γ(𝒳, 𝒳.basicOpen (t r)) :=
      V.2.isLocalization_basicOpen (t r)
    have hJ_le : J r ≤ (𝒥.ideal V).map (ρV r).hom := by
      have h1 : J r ≤ 𝒥.ideal (𝒳.affineBasicOpen (t r)) := by
        rw [← 𝒥.map_ideal (ht_U r)]
        exact Ideal.map_mono (hle (idx r))
      rwa [← 𝒥.map_ideal (ht_V r)] at h1
    obtain ⟨S, hS⟩ := (hfg (idx r)).map (ρU r).hom
    change Ideal.span (S : Set Γ(𝒳, 𝒳.basicOpen (t r))) = J r at hS
    have hlift_el : ∀ y : S, ∃ (x : Γ(𝒳, V.1)) (m : ℕ),
        x ∈ 𝒥.ideal V ∧ ρV r (t r ^ m) * y.1 = ρV r x := by
      intro y
      have hyJ : y.1 ∈ (𝒥.ideal V).map (algebraMap Γ(𝒳, V.1) Γ(𝒳, 𝒳.basicOpen (t r))) :=
        hJ_le (hS ▸ Ideal.subset_span y.2)
      obtain ⟨⟨⟨x, hx𝒥⟩, ⟨_, m, rfl⟩⟩, hmk⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (t r))
          Γ(𝒳, 𝒳.basicOpen (t r))).mp hyJ
      refine ⟨x, m, hx𝒥, ?_⟩
      rw [mul_comm]
      exact hmk
    choose x₀ m₀ hx₀_𝒥 hmul₀ using hlift_el
    refine ⟨S.attach.image x₀, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact hx₀_𝒥 y
    · apply le_antisymm
      · rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        rw [← hmul₀ y]
        exact Ideal.mul_mem_left (J r) _ (hS ▸ Ideal.subset_span y.2)
      · rw [← hS, Ideal.span_le]
        intro y hyS
        have hu : IsUnit (ρV r (t r ^ m₀ ⟨y, hyS⟩)) :=
          IsLocalization.map_units Γ(𝒳, 𝒳.basicOpen (t r))
            (⟨t r ^ m₀ ⟨y, hyS⟩, m₀ ⟨y, hyS⟩, rfl⟩ : Submonoid.powers (t r))
        obtain ⟨u, hu_eq⟩ := hu
        have hmem : ρV r (x₀ ⟨y, hyS⟩) ∈
            (Ideal.span ((S.attach.image x₀ : Finset Γ(𝒳, V.1)) : Set Γ(𝒳, V.1))).map (ρV r).hom :=
          Ideal.mem_map_of_mem _ (Ideal.subset_span
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem x₀ (Finset.mem_attach S ⟨y, hyS⟩))))
        have hy_eq : y = ↑u⁻¹ * ρV r (x₀ ⟨y, hyS⟩) := by
          rw [← hmul₀ ⟨y, hyS⟩, ← hu_eq, ← mul_assoc, Units.inv_mul, one_mul]
        rw [hy_eq]
        exact Ideal.mul_mem_left _ _ hmem
  choose A hA_𝒥 hA_span using hlift
  -- Step 3: On each overlap `D(t r) ⊓ D(t s)`, clear `t r` so `t r ^ n * x` lands in `J s`.
  have hclear : ∀ (r s : R) (x : Γ(𝒳, V.1)), x ∈ A r →
      ∃ n : ℕ, ρV s (t r ^ n * x) ∈ J s := by
    intro r s x hxA
    let D : 𝒳.affineOpens := 𝒳.affineBasicOpen (t r * t s)
    have hD_eq : D.1 = 𝒳.basicOpen (t r) ⊓ 𝒳.basicOpen (t s) := 𝒳.basicOpen_mul (t r) (t s)
    have hD_r : D.1 ≤ 𝒳.basicOpen (t r) := hD_eq ▸ inf_le_left
    have hD_s : D.1 ≤ 𝒳.basicOpen (t s) := hD_eq ▸ inf_le_right
    have hD_basic : D.1 = 𝒳.basicOpen (ρV s (t r)) := by
      rw [Scheme.basicOpen_res, hD_eq, inf_comm]
    let res_sD := 𝒳.presheaf.map (homOfLE hD_s).op
    let : Algebra Γ(𝒳, 𝒳.basicOpen (t s)) Γ(𝒳, D.1) := res_sD.hom.toAlgebra
    have : IsLocalization.Away (ρV s (t r)) Γ(𝒳, D.1) :=
      (𝒳.affineBasicOpen (t s)).2.isLocalization_of_eq_basicOpen (ρV s (t r))
        (homOfLE hD_s) hD_basic
    have hJ_eq : (J r).map (𝒳.presheaf.map (homOfLE hD_r).op).hom =
        (J s).map res_sD.hom := by
      dsimp only [J, ρU, res_sD]
      rw [Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
        ← Functor.map_comp, ← Functor.map_comp]
      exact hcompat (idx r) (idx s) D (hD_r.trans (ht_U r)) (hD_s.trans (ht_U s))
    have hx_Jr : ρV r x ∈ J r := by
      rw [← hA_span r]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Finset.mem_coe.mpr hxA))
    have hx_D : res_sD (ρV s x) ∈ (J s).map res_sD.hom := by
      rw [← hJ_eq]
      have hcomm : res_sD (ρV s x) = 𝒳.presheaf.map (homOfLE hD_r).op (ρV r x) := by
        dsimp only [res_sD, ρV]
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          ← Functor.map_comp, ← Functor.map_comp]
        exact ConcreteCategory.congr_hom (congrArg 𝒳.presheaf.map (Subsingleton.elim _ _)) x
      rw [hcomm]
      exact Ideal.mem_map_of_mem _ hx_Jr
    obtain ⟨_, ⟨n, rfl⟩, hmul⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (ρV s (t r)))
        Γ(𝒳, D.1) (J s) (ρV s x)).mp hx_D
    refine ⟨n, ?_⟩
    simpa only [map_mul, map_pow] using hmul
  choose n hn using hclear
  -- Step 4: Multiply each `A r` by a uniform power `t r ^ M r` and span `I_V`.
  let M : R → ℕ := fun r ↦
    Finset.univ.sup fun s : R ↦ (A r).attach.sup fun x ↦ n r s x.1 x.2
  have hM_ge : ∀ (r s : R) (x : Γ(𝒳, V.1)) (hx : x ∈ A r), n r s x hx ≤ M r := by
    intro r s x hx
    exact (Finset.le_sup (f := fun y : {y // y ∈ A r} ↦ n r s y.1 y.2)
      (Finset.mem_attach (A r) ⟨x, hx⟩)).trans
      (Finset.le_sup (f := fun s' : R ↦ (A r).attach.sup fun y ↦ n r s' y.1 y.2)
        (Finset.mem_univ s))
  let T : Finset Γ(𝒳, V.1) :=
    Finset.univ.biUnion fun r : R ↦ (A r).image fun x ↦ t r ^ M r * x
  let I_V : Ideal Γ(𝒳, V.1) := Ideal.span (T : Set Γ(𝒳, V.1))
  have hIV_fg : I_V.FG := ⟨T, rfl⟩
  have hIV_le : I_V ≤ 𝒥.ideal V := by
    rw [Ideal.span_le]
    intro y hy
    obtain ⟨r, _, hyr⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hy)
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hyr
    exact Ideal.mul_mem_left (𝒥.ideal V) _ (hA_𝒥 r x hxA)
  -- Step 5: Verify `I_V` localizes to `J s` on every `D(t s)`.
  have hIV_loc : ∀ s : R, I_V.map (ρV s).hom = J s := by
    intro s
    apply le_antisymm
    · rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨r, _, hyr⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hy)
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hyr
      have hle_M : n r s x hxA ≤ M r := hM_ge r s x hxA
      have hfac : t r ^ M r * x = t r ^ (M r - n r s x hxA) * (t r ^ n r s x hxA * x) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle_M]
      rw [hfac, map_mul]
      exact Ideal.mul_mem_left (J s) _ (hn r s x hxA)
    · rw [← hA_span s, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hxA : x ∈ A s := Finset.mem_coe.mp hx
      have hmemT : t s ^ M s * x ∈ T :=
        Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Finset.mem_image_of_mem _ hxA⟩
      have hmul_mem : ρV s (t s ^ M s) * ρV s x ∈ I_V.map (ρV s).hom := by
        rw [← map_mul]
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Finset.mem_coe.mpr hmemT))
      let : Algebra Γ(𝒳, V.1) Γ(𝒳, 𝒳.basicOpen (t s)) := (ρV s).hom.toAlgebra
      have : IsLocalization.Away (t s) Γ(𝒳, 𝒳.basicOpen (t s)) :=
        V.2.isLocalization_basicOpen (t s)
      obtain ⟨u, hu⟩ := IsLocalization.map_units Γ(𝒳, 𝒳.basicOpen (t s))
        (⟨t s ^ M s, M s, rfl⟩ : Submonoid.powers (t s))
      have hEq : ρV s x = ↑u⁻¹ * (ρV s (t s ^ M s) * ρV s x) := by
        change ρV s x = ↑u⁻¹ * (algebraMap Γ(𝒳, V.1) Γ(𝒳, 𝒳.basicOpen (t s)) (t s ^ M s) * _)
        rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [hEq]
      exact Ideal.mul_mem_left _ _ hmul_mem
  -- Step 6: Deduce compatibility on every affine open `W ≤ (𝒰 i).1 ⊓ V.1` via partition of unity.
  refine ⟨I_V, hIV_fg, hIV_le, fun i W hWi hWV ↦ ?_⟩
  let Wi : 𝒳.affineOpens := ⟨(𝒰 i).1 ⊓ V.1, hinf (𝒰 i) V⟩
  have hWi_eq : (I i).map (𝒳.presheaf.map (homOfLE (inf_le_left : Wi.1 ≤ (𝒰 i).1)).op).hom =
      I_V.map (𝒳.presheaf.map (homOfLE (inf_le_right : Wi.1 ≤ V.1)).op).hom := by
    let sFam : {b : Γ(𝒳, V.1) // b ∈ F i} → Γ(𝒳, Wi.1) :=
      fun b ↦ 𝒳.presheaf.map (homOfLE (inf_le_right : Wi.1 ≤ V.1)).op b.1
    have hs_open : ∀ b : {b : Γ(𝒳, V.1) // b ∈ F i}, 𝒳.basicOpen (sFam b) = 𝒳.basicOpen b.1 := by
      intro b
      dsimp only [sFam]
      rw [Scheme.basicOpen_res, inf_eq_right.mpr (hF_le i b.1 b.2)]
    have hs_cov : Wi.1 ≤ ⨆ b : {b : Γ(𝒳, V.1) // b ∈ F i}, 𝒳.basicOpen (sFam b) := by
      intro y hy
      obtain ⟨b, hb⟩ := Opens.mem_iSup.mp (hF_cov i hy)
      obtain ⟨hbF, hyb⟩ := Opens.mem_iSup.mp hb
      exact Opens.mem_iSup.mpr ⟨⟨b, hbF⟩, (hs_open ⟨b, hbF⟩).symm ▸ hyb⟩
    have hmap_eq : ∀ b : {b : Γ(𝒳, V.1) // b ∈ F i},
        ((I i).map (𝒳.presheaf.map (homOfLE (inf_le_left : Wi.1 ≤ (𝒰 i).1)).op).hom).map
          (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le (sFam b))).op).hom =
        (I_V.map (𝒳.presheaf.map (homOfLE (inf_le_right : Wi.1 ≤ V.1)).op).hom).map
          (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le (sFam b))).op).hom := by
      intro b
      let r : R := ⟨i, b⟩
      let eD : 𝒳.basicOpen (sFam b) = 𝒳.basicOpen (t r) := hs_open b
      let isoD : Γ(𝒳, 𝒳.basicOpen (t r)) ≅ Γ(𝒳, 𝒳.basicOpen (sFam b)) :=
        𝒳.presheaf.mapIso (eqToIso eD).op
      have hL : (𝒳.presheaf.map (homOfLE (inf_le_left : Wi.1 ≤ (𝒰 i).1)).op) ≫
          𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le (sFam b))).op =
          ρU r ≫ isoD.hom := by
        dsimp only [ρU, isoD]
        rw [Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg 𝒳.presheaf.map (Subsingleton.elim _ _)
      have hR : (𝒳.presheaf.map (homOfLE (inf_le_right : Wi.1 ≤ V.1)).op) ≫
          𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le (sFam b))).op =
          ρV r ≫ isoD.hom := by
        dsimp only [ρV, isoD]
        rw [Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg 𝒳.presheaf.map (Subsingleton.elim _ _)
      rw [Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
        hL, hR, CommRingCat.hom_comp, CommRingCat.hom_comp, ← Ideal.map_map, ← Ideal.map_map,
        hIV_loc r]
    exact le_antisymm
      (ideal_le_of_map_basicOpen_le Wi _ _ sFam hs_cov fun b ↦ (hmap_eq b).le)
      (ideal_le_of_map_basicOpen_le Wi _ _ sFam hs_cov fun b ↦ (hmap_eq b).ge)
  have hW_Wi : W.1 ≤ Wi.1 := le_inf hWi hWV
  have hpush := congrArg
    (fun K : Ideal Γ(𝒳, Wi.1) ↦ K.map (𝒳.presheaf.map (homOfLE hW_Wi).op).hom) hWi_eq
  rw [Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
    ← Functor.map_comp, ← Functor.map_comp] at hpush
  exact hpush

/-- Inductively extend a finitely generated ideal `I₀ ≤ 𝒥(𝒰 0)` across a finite family
`𝒰 : Fin (n + 1) → 𝒳.affineOpens` of affine opens. -/
private lemma exists_compatible_fg_ideals {𝒳 : Scheme.{u}}
    (hinf : ∀ U V : 𝒳.affineOpens, IsAffineOpen (U.1 ⊓ V.1))
    (𝒥 : 𝒳.IdealSheafData) :
    ∀ (n : ℕ) (𝒰 : Fin (n + 1) → 𝒳.affineOpens) (I₀ : Ideal Γ(𝒳, (𝒰 0).1)),
      I₀.FG → I₀ ≤ 𝒥.ideal (𝒰 0) →
      ∃ I : ∀ i : Fin (n + 1), Ideal Γ(𝒳, (𝒰 i).1),
        I 0 = I₀ ∧ (∀ i, (I i).FG) ∧ (∀ i, I i ≤ 𝒥.ideal (𝒰 i)) ∧
          ∀ (i j : Fin (n + 1)) (W : 𝒳.affineOpens)
            (hWi : W.1 ≤ (𝒰 i).1) (hWj : W.1 ≤ (𝒰 j).1),
            (I i).map (𝒳.presheaf.map (homOfLE hWi).op).hom =
              (I j).map (𝒳.presheaf.map (homOfLE hWj).op).hom
  | 0, 𝒰, I₀, hfg₀, hle₀ => by
      refine ⟨fun i ↦ cast (by rw [Fin.eq_zero i]) I₀, rfl, ?_, ?_, ?_⟩
      · intro i; rw [Fin.eq_zero i]; exact hfg₀
      · intro i; rw [Fin.eq_zero i]; exact hle₀
      · intro i j W hWi hWj
        have hi := Fin.eq_zero i; have hj := Fin.eq_zero j
        subst hi; subst hj; rfl
  | n + 1, 𝒰, I₀, hfg₀, hle₀ => by
      let 𝒰' : Fin (n + 1) → 𝒳.affineOpens := fun i ↦ 𝒰 i.castSucc
      obtain ⟨I', hI'0, hI'_fg, hI'_le, hI'_compat⟩ :=
        exists_compatible_fg_ideals hinf 𝒥 n 𝒰' I₀ hfg₀ hle₀
      obtain ⟨I_last, hlast_fg, hlast_le, hlast_compat⟩ :=
        extend_compatible_ideals_step hinf 𝒥 𝒰' I' hI'_fg hI'_le hI'_compat (𝒰 (Fin.last (n + 1)))
      let I : ∀ i : Fin (n + 2), Ideal Γ(𝒳, (𝒰 i).1) :=
        Fin.lastCases I_last I'
      refine ⟨I, ?_, ?_, ?_, ?_⟩
      · exact (Fin.lastCases_castSucc (motive := fun i ↦ Ideal Γ(𝒳, (𝒰 i).1))
          (last := I_last) (cast := I') (0 : Fin (n + 1))).trans hI'0
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [I] using hlast_fg
        · simpa [I] using hI'_fg j
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [I] using hlast_le
        · simpa [I] using hI'_le j
      · intro i j W hWi hWj
        refine Fin.lastCases (motive := fun i ↦ ∀ hWi : W.1 ≤ (𝒰 i).1,
            (I i).map (𝒳.presheaf.map (homOfLE hWi).op).hom =
              (I j).map (𝒳.presheaf.map (homOfLE hWj).op).hom)
          (fun hWi ↦ ?_) (fun i' hWi ↦ ?_) i hWi
        · refine Fin.lastCases (motive := fun j ↦ ∀ hWj : W.1 ≤ (𝒰 j).1,
              (I (Fin.last (n + 1))).map (𝒳.presheaf.map (homOfLE hWi).op).hom =
                (I j).map (𝒳.presheaf.map (homOfLE hWj).op).hom)
            (fun hWj ↦ rfl) (fun j' hWj ↦ ?_) j hWj
          simpa [I] using (hlast_compat j' W hWj hWi).symm
        · refine Fin.lastCases (motive := fun j ↦ ∀ hWj : W.1 ≤ (𝒰 j).1,
              (I i'.castSucc).map (𝒳.presheaf.map (homOfLE hWi).op).hom =
                (I j).map (𝒳.presheaf.map (homOfLE hWj).op).hom)
            (fun hWj ↦ ?_) (fun j' hWj ↦ ?_) j hWj
          · simpa [I] using hlast_compat i' W hWi hWj
          · simpa [I] using hI'_compat i' j' W hWi hWj

/-- **Finite-type ideal sheaf extension**: on a quasi-compact scheme `𝒳` whose affine opens are
closed under binary intersection, any finitely generated ideal `I₀ ≤ 𝒥(𝒱)` on an affine open `𝒱`
extends to a global finite-type ideal sheaf `ℐ ≤ 𝒥` satisfying `ℐ(𝒱) = I₀`. -/
theorem exists_fg_idealSheaf_le_and_ideal_eq {𝒳 : Scheme.{u}} [CompactSpace 𝒳]
    (hinf : ∀ U V : 𝒳.affineOpens, IsAffineOpen (U.1 ⊓ V.1))
    (𝒥 : 𝒳.IdealSheafData) (𝒱 : 𝒳.affineOpens) (I₀ : Ideal Γ(𝒳, 𝒱.1))
    (hI₀_fg : I₀.FG) (hI₀_le : I₀ ≤ 𝒥.ideal 𝒱) :
    ∃ ℐ : 𝒳.IdealSheafData,
      (∀ U : 𝒳.affineOpens, (ℐ.ideal U).FG) ∧ ℐ ≤ 𝒥 ∧ ℐ.ideal 𝒱 = I₀ := by
  classical
  have hpt : ∀ x : 𝒳, ∃ U : 𝒳.affineOpens, x ∈ U.1 := fun x ↦ by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      𝒳.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨⟨U, hU⟩, hxU⟩
  choose U₀ hx₀ using hpt
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : 𝒳 ↦ ((U₀ x).1 : Set 𝒳)) (fun x ↦ (U₀ x).1.isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx₀ x⟩)
  let eF := F.equivFin
  let 𝒰 : Fin (F.card + 1) → 𝒳.affineOpens := Fin.cons 𝒱 (fun i ↦ U₀ (eF.symm i).1)
  have hcov : ⨆ i : Fin (F.card + 1), (𝒰 i).1 = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    refine Opens.mem_iSup.mpr ⟨(eF ⟨y, hyF⟩).succ, ?_⟩
    simpa [𝒰, eF] using hxy
  obtain ⟨I, hI0, hI_fg, hI_le, hI_compat⟩ :=
    exists_compatible_fg_ideals hinf 𝒥 F.card 𝒰 I₀ hI₀_fg hI₀_le
  obtain ⟨ℐ, hℐ⟩ := idealSheaf_glue_of_finite_affineCover hinf 𝒰 I hI_compat
  refine ⟨ℐ, ?_, ?_, ?_⟩
  · exact idealSheaf_fg_of_affineCover ℐ 𝒰 hcov fun i ↦ (hℐ i).symm ▸ hI_fg i
  · exact Scheme.IdealSheafData.le_of_iSup_eq_top 𝒰 hcov fun i ↦ (hℐ i).symm ▸ hI_le i
  · exact (hℐ 0).trans hI0

end IdealSheafExtension

/-! ### Section 2: Point Separation by Model Functions -/

section PointSeparation

omit [IsUltrametricDist K] in
/-- Two distinct Berkovich points lying over the same affine open `U` have different evaluation
seminorms on some regular function `f ∈ Γ(X, U)`. -/
theorem exists_evalNorm_ne_of_mem_affineOpen {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (U : X.affineOpens) {p q : X.BerkovichAnalytification K}
    (hp : p.point ∈ U.1) (hq : q.point ∈ U.1) (hpq : p ≠ q) :
    ∃ f : Γ(X, U.1), X.evalNorm K U.1 f p ≠ X.evalNorm K U.1 f q := by
  by_contra h
  push Not at h
  have hU : IsAffineOpen U.1 := U.2
  -- First show `p.point = q.point` via the affine chart `hU.fromSpec`.
  obtain ⟨xp, hxp⟩ := hU.range_fromSpec.ge hp
  obtain ⟨xq, hxq⟩ := hU.range_fromSpec.ge hq
  have hx_eq : xp = xq := by
    apply PrimeSpectrum.ext
    ext f
    have hp_iff : f ∉ xp.asIdeal ↔ 0 < X.evalNorm K U.1 f p := by
      have h1 : f ∉ xp.asIdeal ↔ xp ∈ PrimeSpectrum.basicOpen f := Iff.rfl
      rw [h1, ← hU.fromSpec_preimage_basicOpen]
      change hU.fromSpec xp ∈ X.basicOpen f ↔ 0 < X.evalNorm K U.1 f p
      rw [hxp, X.evalNorm_pos_iff]
    have hq_iff : f ∉ xq.asIdeal ↔ 0 < X.evalNorm K U.1 f q := by
      have h1 : f ∉ xq.asIdeal ↔ xq ∈ PrimeSpectrum.basicOpen f := Iff.rfl
      rw [h1, ← hU.fromSpec_preimage_basicOpen]
      change hU.fromSpec xq ∈ X.basicOpen f ↔ 0 < X.evalNorm K U.1 f q
      rw [hxq, X.evalNorm_pos_iff]
    rw [← not_iff_not, hp_iff, hq_iff, h f]
  have hpt : p.point = q.point := by rw [← hxp, ← hxq, hx_eq]
  -- Now show `p = q` by showing their seminorms agree on every element of `κ(p.point)`.
  apply hpq
  rcases p with ⟨x, sp, hp_ul, hp_ext⟩
  rcases q with ⟨xq', sq, hq_ul, hq_ext⟩
  dsimp only at hpt hp hq h
  subst hpt
  congr 1
  ext a
  obtain ⟨s, rfl⟩ := X.residue_surjective x a
  obtain ⟨V, hxV, t, rfl⟩ := X.presheaf.exists_germ_eq s
  obtain ⟨g, hDg_le, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hp
  let t' : Γ(X, X.basicOpen g) := X.presheaf.map (homOfLE hDg_le).op t
  let res_g := X.presheaf.map (homOfLE (X.basicOpen_le g)).op
  let : Algebra Γ(X, U.1) Γ(X, X.basicOpen g) := res_g.hom.toAlgebra
  have : IsLocalization.Away g Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
  obtain ⟨n, f, hf⟩ := IsLocalization.Away.surj g t'
  have heval_eq : X.evaluation U.1 x hp f =
      X.evaluation V x hxV t * (X.evaluation U.1 x hp g) ^ n := by
    have h1 : X.evaluation U.1 x hp f = X.evaluation (X.basicOpen g) x hxg (res_g f) := by
      simp [res_g, Scheme.evaluation, TopCat.Presheaf.germ_res_apply]
    have h2 : X.evaluation (X.basicOpen g) x hxg t' = X.evaluation V x hxV t := by
      simp [t', Scheme.evaluation, TopCat.Presheaf.germ_res_apply]
    have h3 : X.evaluation (X.basicOpen g) x hxg (res_g g) = X.evaluation U.1 x hp g := by
      simp [res_g, Scheme.evaluation, TopCat.Presheaf.germ_res_apply]
    have hf' : res_g f = t' * (res_g g) ^ n := hf.symm
    rw [h1, hf', map_mul, map_pow, h2, h3]
  have hfg_eq : ∀ u : Γ(X, U.1), sp (X.evaluation U.1 x hp u) = sq (X.evaluation U.1 x hp u) := by
    intro u
    have hu := h u
    rwa [Scheme.evalNorm_of_mem _ hp, Scheme.evalNorm_of_mem _ hp] at hu
  have hgn_ne : sp (X.evaluation U.1 x hp g) ^ n ≠ 0 := by
    have hne : X.evaluation U.1 x hp g ≠ 0 :=
      (X.evaluation_ne_zero_iff_mem_basicOpen x hp g).mpr hxg
    have hsp_g : sp (X.evaluation U.1 x hp g) ≠ 0 := by
      intro h0
      have hmul : sp (X.evaluation U.1 x hp g) * sp (X.evaluation U.1 x hp g)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hne, map_one]
      rw [h0, zero_mul] at hmul
      exact zero_ne_one hmul
    exact pow_ne_zero n hsp_g
  have hprod : sp (X.evaluation V x hxV t) * sp (X.evaluation U.1 x hp g) ^ n =
      sq (X.evaluation V x hxV t) * sp (X.evaluation U.1 x hp g) ^ n := by
    have h1 := hfg_eq f
    rw [heval_eq, map_mul, map_pow, map_mul, map_pow, ← hfg_eq g] at h1
    exact h1
  exact mul_right_cancel₀ hgn_ne hprod

/-- Adding a power of the global pseudo-uniformizer `modelUniformizerTop 𝒳 ϖ ^ N` to an ideal
sheaf produces an ideal sheaf that pulls back to `⊤` on the generic fiber `X`. -/
private lemma comap_sup_modelUniformizer_pow_eq_top {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ϖ : NormedField.valuationSubring K) (hϖ0 : (ϖ : K) ≠ 0) (N : ℕ)
    (ℐ₀ : 𝒳.IdealSheafData) :
    (ℐ₀ ⊔ Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {modelUniformizerTop 𝒳 ϖ ^ N})).comap j = ⊤ := by
  refine top_unique ?_
  have hle : (Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {modelUniformizerTop 𝒳 ϖ ^ N})).comap j ≤
      (ℐ₀ ⊔ Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {modelUniformizerTop 𝒳 ϖ ^ N})).comap j :=
    Scheme.IdealSheafData.comap_mono j le_sup_right
  refine le_trans ?_ hle
  rw [Scheme.IdealSheafData.comap_ofIdealTop, Ideal.map_span, Set.image_singleton]
  have hunit : IsUnit (j.appTop (modelUniformizerTop 𝒳 ϖ ^ N)) := by
    rw [map_pow]
    refine IsUnit.pow N ?_
    have h1 : j.appTop (modelUniformizerTop 𝒳 ϖ) =
        (X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (ϖ : K)) := by
      have h := app_modelUniformizer h𝒳 ϖ ⊤
      rw [modelUniformizer_top] at h
      exact h.trans (by
        change (X.presheaf.map (𝟙 (op (⊤ : X.Opens)))) _ = _
        rw [X.presheaf.map_id]; rfl)
    rw [h1]
    exact IsUnit.map (X ↘ Spec (.of K)).appTop.hom
      (IsUnit.map (Scheme.ΓSpecIso (.of K)).inv.hom (isUnit_iff_ne_zero.mpr hϖ0))
  have htop : Ideal.span {j.appTop (modelUniformizerTop 𝒳 ϖ ^ N)} = ⊤ :=
    Ideal.span_singleton_eq_top.mpr hunit
  rw [htop]
  exact le_of_eq (by ext U : 2; simp [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_top])

/-- The ideal of `ofIdealTop (Ideal.span {modelUniformizerTop 𝒳 ϖ ^ N})` on any affine open `U`
is `Ideal.span {modelUniformizer 𝒳 ϖ U.1 ^ N}`. -/
private lemma ideal_ofIdealTop_modelUniformizer_pow {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) (N : ℕ) (U : 𝒳.affineOpens) :
    (Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {modelUniformizerTop 𝒳 ϖ ^ N})).ideal U =
      Ideal.span {modelUniformizer 𝒳 ϖ U.1 ^ N} := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]
  simp only [map_pow, map_modelUniformizerTop]

/-- Helper for Case A: if `reductionCenter h𝒳 p ∉ closure {reductionCenter h𝒳 q}`, there exists
a model function `φ ∈ modelFunctions K X` with `φ q < φ p`. -/
private lemma exists_modelFunction_lt_of_notMem_closure {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ϖ : NormedField.valuationSubring K) (hϖ0 : (ϖ : K) ≠ 0) (hϖ1 : ‖(ϖ : K)‖ < 1)
    {p q : X.BerkovichAnalytification K}
    (hnot : reductionCenter h𝒳 p ∉ closure ({reductionCenter h𝒳 q} : Set 𝒳)) :
    ∃ φ ∈ modelFunctions K X, φ q < φ p := by
  classical
  have : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  have : IsSeparated (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := inferInstance
  have : CompactSpace 𝒳 :=
    QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
  have hinf : ∀ U V : 𝒳.affineOpens, IsAffineOpen (U.1 ⊓ V.1) := fun U V ↦
    (isAffineOpen_inter_and_exists_sum_mul
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) U.2 V.2).1
  obtain ⟨_, ⟨𝒱_op, h𝒱_aff, rfl⟩, hp𝒱, h𝒱_sub⟩ :=
    𝒳.isBasis_affineOpens.exists_subset_of_mem_open hnot isClosed_closure.isOpen_compl
  let 𝒱 : 𝒳.affineOpens := ⟨𝒱_op, h𝒱_aff⟩
  have h𝒱 : IsAffineOpen 𝒱.1 := h𝒱_aff
  let Z : Closeds 𝒳 := ⟨closure {reductionCenter h𝒳 q}, isClosed_closure⟩
  let 𝒥 : 𝒳.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  have h𝒥𝒱 : 𝒥.ideal 𝒱 = ⊤ := by
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
    trans PrimeSpectrum.vanishingIdeal (∅ : Set (PrimeSpectrum Γ(𝒳, 𝒱.1)))
    · congr 1
      exact Set.eq_empty_of_forall_notMem fun z hz ↦ h𝒱_sub (h𝒱.range_fromSpec.le ⟨z, rfl⟩) hz
    · exact PrimeSpectrum.vanishingIdeal_empty
  obtain ⟨ℐ₀, hℐ₀_fg, hℐ₀_le, hℐ₀_𝒱⟩ :=
    exists_fg_idealSheaf_le_and_ideal_eq hinf 𝒥 𝒱 ⊤ ⟨{1}, by simp⟩ (by rw [h𝒥𝒱])
  let ℐ : 𝒳.IdealSheafData :=
    ℐ₀ ⊔ Scheme.IdealSheafData.ofIdealTop (Ideal.span {modelUniformizerTop 𝒳 ϖ ^ 1})
  have hℐ_fg : ∀ U : 𝒳.affineOpens, (ℐ.ideal U).FG := fun U ↦ by
    change (ℐ₀.ideal U ⊔ _).FG
    rw [ideal_ofIdealTop_modelUniformizer_pow K ϖ 1 U]
    exact Submodule.FG.sup (hℐ₀_fg U) ⟨{modelUniformizer 𝒳 ϖ U.1 ^ 1}, by simp⟩
  have hℐ_gen : ℐ.comap j = ⊤ := comap_sup_modelUniformizer_pow_eq_top K h𝒳 ϖ hϖ0 1 ℐ₀
  obtain ⟨φ, hφ_z, hφ_eval⟩ := exists_modelFunction_of_idealSheaf h𝒳 ℐ hℐ_fg hℐ_gen
  refine ⟨φ, (mem_modelFunctions_iff_exists_nat_smul K).mpr ⟨1, one_pos, by simpa using hφ_z⟩, ?_⟩
  -- Compute `φ p = 0` on `𝒱`.
  have hℐ𝒱 : ℐ.ideal 𝒱 = Ideal.span ({(1 : Γ(𝒳, 𝒱.1))} : Finset Γ(𝒳, 𝒱.1)) := by
    change ℐ₀.ideal 𝒱 ⊔ _ = _
    rw [hℐ₀_𝒱, top_sup_eq]
    simp
  have hφp : φ p = 0 := by
    have hp_val := hφ_eval p 𝒱 hp𝒱 {1} (Finset.singleton_nonempty 1) hℐ𝒱.symm
    rw [hp_val, Finset.sup'_singleton, map_one,
      X.evalNorm_one (mem_of_reductionCenter_mem h𝒳 hp𝒱), Real.log_one]
  -- Bound `φ q < 0` on an affine neighborhood `𝒲 ∋ reductionCenter h𝒳 q`.
  obtain ⟨_, ⟨𝒲_op, h𝒲_aff, rfl⟩, hq𝒲, -⟩ :=
    𝒳.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (reductionCenter h𝒳 q))
      isOpen_univ
  let 𝒲 : 𝒳.affineOpens := ⟨𝒲_op, h𝒲_aff⟩
  have h𝒲 : IsAffineOpen 𝒲.1 := h𝒲_aff
  obtain ⟨S₀, hS₀⟩ := hℐ₀_fg 𝒲
  let S : Finset Γ(𝒳, 𝒲.1) := insert (modelUniformizer 𝒳 ϖ 𝒲.1) S₀
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  have hS_span : Ideal.span (S : Set Γ(𝒳, 𝒲.1)) = ℐ.ideal 𝒲 := by
    simp only [S, Finset.coe_insert]
    change Ideal.span (insert (modelUniformizer 𝒳 ϖ 𝒲.1) (S₀ : Set Γ(𝒳, 𝒲.1))) =
      ℐ₀.ideal 𝒲 ⊔ _
    rw [ideal_ofIdealTop_modelUniformizer_pow K ϖ 1 𝒲, pow_one, ← hS₀,
      Set.insert_eq, Ideal.span_union, sup_comm]
  have hφq := hφ_eval q 𝒲 hq𝒲 S hS_ne hS_span
  have hsup_lt : S.sup' hS_ne (fun g ↦ X.evalNorm K (j ⁻¹ᵁ 𝒲.1) (j.app 𝒲.1 g) q) < 1 := by
    rw [Finset.sup'_lt_iff]
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hgS₀
    · rw [evalNorm_modelUniformizer h𝒳 ϖ 𝒲.1 (mem_of_reductionCenter_mem h𝒳 hq𝒲)]
      exact hϖ1
    · have hg_𝒥 : g ∈ 𝒥.ideal 𝒲 := hℐ₀_le 𝒲 (hS₀ ▸ Ideal.subset_span hgS₀)
      rw [Scheme.IdealSheafData.vanishingIdeal_ideal] at hg_𝒥
      obtain ⟨yq, hyq⟩ := h𝒲.range_fromSpec.ge hq𝒲
      have hyqZ : yq ∈ h𝒲.fromSpec ⁻¹' (Z : Set 𝒳) := by
        change h𝒲.fromSpec yq ∈ (Z : Set 𝒳)
        rw [hyq]
        exact subset_closure (Set.mem_singleton _)
      have hg_mem : g ∈ yq.asIdeal := (PrimeSpectrum.mem_vanishingIdeal _ _).mp hg_𝒥 yq hyqZ
      have hnot_basic : reductionCenter h𝒳 q ∉ 𝒳.basicOpen g := by
        intro hmem
        have hmem' : yq ∈ h𝒲.fromSpec ⁻¹ᵁ 𝒳.basicOpen g := by
          change h𝒲.fromSpec yq ∈ 𝒳.basicOpen g
          rwa [hyq]
        rw [h𝒲.fromSpec_preimage_basicOpen] at hmem'
        exact hmem' hg_mem
      exact evalNorm_pullback_lt_one_of_notMem_basicOpen_reductionCenter h𝒳 q g hq𝒲 hnot_basic
  have hsup_pos : 0 < S.sup' hS_ne (fun g ↦ X.evalNorm K (j ⁻¹ᵁ 𝒲.1) (j.app 𝒲.1 g) q) := by
    have hmem : modelUniformizer 𝒳 ϖ 𝒲.1 ∈ S := Finset.mem_insert_self _ _
    have hpos : 0 < X.evalNorm K (j ⁻¹ᵁ 𝒲.1) (j.app 𝒲.1 (modelUniformizer 𝒳 ϖ 𝒲.1)) q := by
      rw [evalNorm_modelUniformizer h𝒳 ϖ 𝒲.1 (mem_of_reductionCenter_mem h𝒳 hq𝒲)]
      exact norm_pos_iff.mpr hϖ0
    exact lt_of_lt_of_le hpos
      (Finset.le_sup' (fun g ↦ X.evalNorm K (j ⁻¹ᵁ 𝒲.1) (j.app 𝒲.1 g) q) hmem)
  rw [hφp, hφq]
  exact Real.log_neg hsup_pos hsup_lt

/-- Helper for Case B: if `p` and `q` share an affine open `𝒱` containing both reduction centers
and some section `g ∈ Γ(𝒳, 𝒱)` satisfies `|j^* g|(q) < |j^* g|(p)`, there exists a model function
`φ ∈ modelFunctions K X` with `φ q < φ p`. -/
private lemma exists_modelFunction_lt_of_same_chart {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (ϖ : NormedField.valuationSubring K) (hϖ0 : (ϖ : K) ≠ 0) (hϖ1 : ‖(ϖ : K)‖ < 1)
    {p q : X.BerkovichAnalytification K} (𝒱 : 𝒳.affineOpens)
    (hp𝒱 : reductionCenter h𝒳 p ∈ 𝒱.1) (hq𝒱 : reductionCenter h𝒳 q ∈ 𝒱.1)
    (g : Γ(𝒳, 𝒱.1))
    (hlt : X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 g) q <
      X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 g) p) :
    ∃ φ ∈ modelFunctions K X, φ q < φ p := by
  classical
  have : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  have : IsSeparated (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := inferInstance
  have : CompactSpace 𝒳 :=
    QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
  have hinf : ∀ U V : 𝒳.affineOpens, IsAffineOpen (U.1 ⊓ V.1) := fun U V ↦
    (isAffineOpen_inter_and_exists_sum_mul
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) U.2 V.2).1
  have hg_pos : 0 < X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 g) p :=
    lt_of_le_of_lt (X.evalNorm_nonneg _ _ _) hlt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hg_pos hϖ1
  let I₀ : Ideal Γ(𝒳, 𝒱.1) := Ideal.span {g, modelUniformizer 𝒳 ϖ 𝒱.1 ^ N}
  have : IsAffineHom 𝒱.1.ι := isAffineHom_ι_of_forall_inf hinf 𝒱
  let 𝒥 : 𝒳.IdealSheafData :=
    (Scheme.IdealSheafData.ofIdealTop (I₀.map 𝒱.1.topIso.inv.hom)).map 𝒱.1.ι
  have h𝒥𝒱 : 𝒥.ideal 𝒱 = I₀ := by
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom, Scheme.IdealSheafData.ofIdealTop_ideal,
      Ideal.map_map]
    let e_top : Γ(𝒱.1.toScheme, 𝒱.1.ι ⁻¹ᵁ 𝒱.1) ≅ Γ(𝒱.1.toScheme, ⊤) :=
      𝒱.1.toScheme.presheaf.mapIso (eqToIso 𝒱.1.ι_preimage_self.symm).op
    have hcomp : 𝒱.1.ι.app 𝒱.1 ≫ e_top.hom = 𝒱.1.topIso.inv := by
      have h1 : 𝒱.1.ι.app 𝒱.1 ≫ e_top.hom = 𝒱.1.ι.appLE 𝒱.1 ⊤ 𝒱.1.ι_preimage_self.ge := by
        rw [Scheme.Hom.appLE]
        congr 1
      rw [h1, Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      exact congrArg 𝒳.presheaf.map (Subsingleton.elim _ _)
    have hι : 𝒱.1.ι.app 𝒱.1 = 𝒱.1.topIso.inv ≫ e_top.inv := by
      rw [← hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have heinv : 𝒱.1.toScheme.presheaf.map (homOfLE (le_top : 𝒱.1.ι ⁻¹ᵁ 𝒱.1 ≤ ⊤)).op =
        e_top.inv := by
      dsimp only [e_top]
      rw [Functor.mapIso_inv]
      exact congrArg 𝒱.1.toScheme.presheaf.map (Subsingleton.elim _ _)
    rw [← CommRingCat.hom_comp, heinv, hι]
    exact Ideal.comap_map_of_bijective _
      (ConcreteCategory.bijective_of_isIso (𝒱.1.topIso.inv ≫ e_top.inv))
  let S : Finset Γ(𝒳, 𝒱.1) := {g, modelUniformizer 𝒳 ϖ 𝒱.1 ^ N}
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  have hI₀_fg : I₀.FG := ⟨S, by simp [I₀, S]⟩
  obtain ⟨ℐ₀, hℐ₀_fg, _, hℐ₀_𝒱⟩ :=
    exists_fg_idealSheaf_le_and_ideal_eq hinf 𝒥 𝒱 I₀ hI₀_fg (le_of_eq h𝒥𝒱.symm)
  let ℐ : 𝒳.IdealSheafData :=
    ℐ₀ ⊔ Scheme.IdealSheafData.ofIdealTop (Ideal.span {modelUniformizerTop 𝒳 ϖ ^ N})
  have hℐ_fg : ∀ U : 𝒳.affineOpens, (ℐ.ideal U).FG := fun U ↦ by
    change (ℐ₀.ideal U ⊔ _).FG
    rw [ideal_ofIdealTop_modelUniformizer_pow K ϖ N U]
    exact Submodule.FG.sup (hℐ₀_fg U) ⟨{modelUniformizer 𝒳 ϖ U.1 ^ N}, by simp⟩
  have hℐ_gen : ℐ.comap j = ⊤ := comap_sup_modelUniformizer_pow_eq_top K h𝒳 ϖ hϖ0 N ℐ₀
  obtain ⟨φ, hφ_z, hφ_eval⟩ := exists_modelFunction_of_idealSheaf h𝒳 ℐ hℐ_fg hℐ_gen
  refine ⟨φ, (mem_modelFunctions_iff_exists_nat_smul K).mpr ⟨1, one_pos, by simpa using hφ_z⟩, ?_⟩
  have hS_span : Ideal.span (S : Set Γ(𝒳, 𝒱.1)) = ℐ.ideal 𝒱 := by
    change Ideal.span (S : Set Γ(𝒳, 𝒱.1)) = ℐ₀.ideal 𝒱 ⊔ _
    rw [hℐ₀_𝒱, ideal_ofIdealTop_modelUniformizer_pow K ϖ N 𝒱]
    have hsub : Ideal.span {modelUniformizer 𝒳 ϖ 𝒱.1 ^ N} ≤ I₀ :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (by simp)))
    rw [sup_eq_left.mpr hsub]
    simp [I₀, S]
  have hφp := hφ_eval p 𝒱 hp𝒱 S hS_ne hS_span
  have hφq := hφ_eval q 𝒱 hq𝒱 S hS_ne hS_span
  have hϖN_p : X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 (modelUniformizer 𝒳 ϖ 𝒱.1 ^ N)) p =
      ‖(ϖ : K)‖ ^ N := by
    rw [map_pow, evalNorm_pow _ _ _ (mem_of_reductionCenter_mem h𝒳 hp𝒱),
      evalNorm_modelUniformizer h𝒳 ϖ 𝒱.1 (mem_of_reductionCenter_mem h𝒳 hp𝒱)]
  have hϖN_q : X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 (modelUniformizer 𝒳 ϖ 𝒱.1 ^ N)) q =
      ‖(ϖ : K)‖ ^ N := by
    rw [map_pow, evalNorm_pow _ _ _ (mem_of_reductionCenter_mem h𝒳 hq𝒱),
      evalNorm_modelUniformizer h𝒳 ϖ 𝒱.1 (mem_of_reductionCenter_mem h𝒳 hq𝒱)]
  have hsup_p : S.sup' hS_ne (fun h ↦ X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 h) p) =
      X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 g) p := by
    rw [show S.sup' hS_ne (fun h ↦ X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 h) p) =
        max (X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 g) p)
          (X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 (modelUniformizer 𝒳 ϖ 𝒱.1 ^ N)) p) by
      simp only [S, Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton],
      hϖN_p, max_eq_left hN.le]
  have hsup_q : S.sup' hS_ne (fun h ↦ X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 h) q) =
      max (X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 g) q) (‖(ϖ : K)‖ ^ N) := by
    rw [show S.sup' hS_ne (fun h ↦ X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 h) q) =
        max (X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 g) q)
          (X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 (modelUniformizer 𝒳 ϖ 𝒱.1 ^ N)) q) by
      simp only [S, Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton],
      hϖN_q]
  rw [hφp, hφq, hsup_p, hsup_q]
  refine Real.log_lt_log ?_ (max_lt hlt hN)
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hϖ0) N) (le_max_right _ _)

/-- **Point separation by model functions**: for any proper variety `X` over `K` and any two
distinct points `p ≠ q ∈ X^{\mathrm{an}}`, there exists `φ ∈ modelFunctions K X` with
`φ p ≠ φ q`. -/
theorem exists_modelFunction_ne {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] {p q : X.BerkovichAnalytification K} (hpq : p ≠ q) :
    ∃ φ ∈ modelFunctions K X, φ p ≠ φ q := by
  obtain ⟨𝒳, _, j, h𝒳⟩ := exists_isProperFlatModelOver K X
  obtain ⟨ϖ, hϖ0, hϖ1, _⟩ := exists_pseudoUniformizer K
  by_cases hred : reductionCenter h𝒳 p = reductionCenter h𝒳 q
  · -- Case B: same reduction center on `𝒳`.
    obtain ⟨_, ⟨𝒱_op, h𝒱_aff, rfl⟩, hp𝒱, -⟩ :=
      𝒳.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (reductionCenter h𝒳 p))
        isOpen_univ
    let 𝒱 : 𝒳.affineOpens := ⟨𝒱_op, h𝒱_aff⟩
    have hq𝒱 : reductionCenter h𝒳 q ∈ 𝒱.1 := hred ▸ hp𝒱
    let U : X.affineOpens := ⟨j ⁻¹ᵁ 𝒱.1, isAffineOpen_preimage_model h𝒳 𝒱⟩
    have hpU : p.point ∈ U.1 := mem_of_reductionCenter_mem h𝒳 hp𝒱
    have hqU : q.point ∈ U.1 := mem_of_reductionCenter_mem h𝒳 hq𝒱
    obtain ⟨f, hf_ne⟩ := exists_evalNorm_ne_of_mem_affineOpen K U hpU hqU hpq
    obtain ⟨n, g, hg⟩ := exists_mul_pow_eq_model_app h𝒳 ϖ 𝒱 f
    have hg_ne : X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 g) p ≠
        X.evalNorm K (j ⁻¹ᵁ 𝒱.1) (j.app 𝒱.1 g) q := by
      intro heq
      rw [hg, X.evalNorm_mul, X.evalNorm_mul, evalNorm_pow _ _ _ hpU, evalNorm_pow _ _ _ hqU,
        evalNorm_modelUniformizer h𝒳 ϖ 𝒱.1 hpU,
        evalNorm_modelUniformizer h𝒳 ϖ 𝒱.1 hqU] at heq
      exact hf_ne (mul_left_cancel₀ (pow_ne_zero n (norm_ne_zero_iff.mpr hϖ0)) heq)
    rcases lt_or_gt_of_ne hg_ne with hlt | hgt
    · obtain ⟨φ, hφ, hφ_lt⟩ :=
        exists_modelFunction_lt_of_same_chart K h𝒳 ϖ hϖ0 hϖ1 𝒱 hq𝒱 hp𝒱 g hlt
      exact ⟨φ, hφ, hφ_lt.ne⟩
    · obtain ⟨φ, hφ, hφ_lt⟩ :=
        exists_modelFunction_lt_of_same_chart K h𝒳 ϖ hϖ0 hϖ1 𝒱 hp𝒱 hq𝒱 g hgt
      exact ⟨φ, hφ, hφ_lt.ne'⟩
  · -- Case A: distinct reduction centers on the T0 space `𝒳`.
    have hnot : reductionCenter h𝒳 p ∉ closure ({reductionCenter h𝒳 q} : Set 𝒳) ∨
        reductionCenter h𝒳 q ∉ closure ({reductionCenter h𝒳 p} : Set 𝒳) := by
      by_contra hboth
      push Not at hboth
      have h1 : reductionCenter h𝒳 q ⤳ reductionCenter h𝒳 p :=
        specializes_iff_mem_closure.mpr hboth.1
      have h2 : reductionCenter h𝒳 p ⤳ reductionCenter h𝒳 q :=
        specializes_iff_mem_closure.mpr hboth.2
      exact hred (h2.antisymm h1).eq
    rcases hnot with hp_not | hq_not
    · obtain ⟨φ, hφ, hφ_lt⟩ :=
        exists_modelFunction_lt_of_notMem_closure K h𝒳 ϖ hϖ0 hϖ1 hp_not
      exact ⟨φ, hφ, hφ_lt.ne'⟩
    · obtain ⟨φ, hφ, hφ_lt⟩ :=
        exists_modelFunction_lt_of_notMem_closure K h𝒳 ϖ hϖ0 hϖ1 hq_not
      exact ⟨φ, hφ, hφ_lt.ne⟩

end PointSeparation

/-! ### Section 3: Stone–Weierstrass Density -/

section StoneWeierstrassDensity

/-- **Gubler's Model-Function Density Theorem**: on a proper variety `X` over a nontrivially valued
ultrametric field `K` with compact Berkovich analytification `X^{\mathrm{an}}`, the `ℚ`-model
functions `modelFunctions K X` are uniformly dense in `C(X^{\mathrm{an}}, ℝ)`. -/
theorem gubler_model_function_density_proof (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)] :
    Dense (modelFunctions K X) := by
  let L : Set C(X.BerkovichAnalytification K, ℝ) := closure (modelFunctions K X)
  have hL_closed : IsClosed L := isClosed_closure
  have hne_L : L.Nonempty := ⟨0, subset_closure (zero_mem_modelFunctions X)⟩
  have hadd_L : ∀ f ∈ L, ∀ g ∈ L, f + g ∈ L := by
    intro f hf g hg
    have hpair : (f, g) ∈ closure (modelFunctions K X ×ˢ modelFunctions K X) := by
      rw [closure_prod_eq]; exact ⟨hf, hg⟩
    have himg := image_closure_subset_closure_image (f := fun p :
        C(X.BerkovichAnalytification K, ℝ) × C(X.BerkovichAnalytification K, ℝ) ↦ p.1 + p.2)
      continuous_add ⟨(f, g), hpair, rfl⟩
    refine closure_mono ?_ himg
    rintro _ ⟨⟨f₀, g₀⟩, ⟨hf₀, hg₀⟩, rfl⟩
    exact add_mem_modelFunctions hf₀ hg₀
  have hqsmul_L : ∀ (q : ℚ) {f : C(X.BerkovichAnalytification K, ℝ)}, f ∈ L → (q : ℝ) • f ∈ L := by
    intro q f hf
    have himg := image_closure_subset_closure_image
      (f := fun g : C(X.BerkovichAnalytification K, ℝ) ↦ (q : ℝ) • g)
      (continuous_const_smul (q : ℝ)) ⟨f, hf, rfl⟩
    refine closure_mono ?_ himg
    rintro _ ⟨f₀, hf₀, rfl⟩
    exact rat_smul_mem_modelFunctions q hf₀
  have hsmul_L : ∀ (c : ℝ) {f : C(X.BerkovichAnalytification K, ℝ)}, f ∈ L → c • f ∈ L := by
    intro c f hf
    have hcont : Continuous (fun r : ℝ ↦ r • f) := continuous_id.smul continuous_const
    have hc_mem : c ∈ closure (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast c
    have himg := image_closure_subset_closure_image hcont ⟨c, hc_mem, rfl⟩
    rw [← hL_closed.closure_eq]
    refine closure_mono ?_ himg
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact hqsmul_L q hf
  have hconst_L : ∀ c : ℝ, ContinuousMap.const (X.BerkovichAnalytification K) c ∈ L := by
    intro c
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx; linarith
    let a : Kˣ := Units.mk0 x hx0
    have hlog_pos : 0 < Real.log ‖(a : K)‖ := Real.log_pos hx
    have hg1 : ContinuousMap.const (X.BerkovichAnalytification K) (Real.log ‖(a : K)‖) ∈ L := by
      have hmem := add_const_rat_mul_log_norm_mem_modelFunctions K
        (zero_mem_modelFunctions X) 1 a
      simp only [zero_add, Rat.cast_one, one_mul] at hmem
      exact subset_closure hmem
    have heq : ContinuousMap.const (X.BerkovichAnalytification K) c =
        (c / Real.log ‖(a : K)‖) •
          ContinuousMap.const (X.BerkovichAnalytification K) (Real.log ‖(a : K)‖) := by
      ext p
      simp [div_mul_cancel₀ c hlog_pos.ne']
    rw [heq]
    exact hsmul_L _ hg1
  have hsup_L : ∀ f ∈ L, ∀ g ∈ L, f ⊔ g ∈ L := by
    intro f hf g hg
    rw [← hL_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨f₀, hf₀, hdf⟩ := Metric.mem_closure_iff.mp hf ε hε
    obtain ⟨g₀, hg₀, hdg⟩ := Metric.mem_closure_iff.mp hg ε hε
    refine ⟨f₀ ⊔ g₀, subset_closure (sup_mem_modelFunctions hf₀ hg₀), ?_⟩
    rw [ContinuousMap.dist_lt_iff hε]
    intro p
    have hfp : |f p - f₀ p| < ε := by
      simpa only [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist p).trans_lt hdf
    have hgp : |g p - g₀ p| < ε := by
      simpa only [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist p).trans_lt hdg
    rw [Real.dist_eq, ContinuousMap.sup_apply, ContinuousMap.sup_apply]
    exact (abs_max_sub_max_le_max (f p) (g p) (f₀ p) (g₀ p)).trans_lt (max_lt hfp hgp)
  have hinf_L : ∀ f ∈ L, ∀ g ∈ L, f ⊓ g ∈ L := by
    intro f hf g hg
    rw [← hL_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨f₀, hf₀, hdf⟩ := Metric.mem_closure_iff.mp hf ε hε
    obtain ⟨g₀, hg₀, hdg⟩ := Metric.mem_closure_iff.mp hg ε hε
    refine ⟨f₀ ⊓ g₀, subset_closure (inf_mem_modelFunctions hf₀ hg₀), ?_⟩
    rw [ContinuousMap.dist_lt_iff hε]
    intro p
    have hfp : |f p - f₀ p| < ε := by
      simpa only [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist p).trans_lt hdf
    have hgp : |g p - g₀ p| < ε := by
      simpa only [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist p).trans_lt hdg
    rw [Real.dist_eq, ContinuousMap.inf_apply, ContinuousMap.inf_apply]
    exact (abs_min_sub_min_le_max (f p) (g p) (f₀ p) (g₀ p)).trans_lt (max_lt hfp hgp)
  have hsep_L : L.SeparatesPointsStrongly := by
    intro f p q
    by_cases hpq : p = q
    · refine ⟨ContinuousMap.const _ (f p), hconst_L (f p), rfl, ?_⟩
      simp [hpq]
    · obtain ⟨φ, hφ, hφ_ne⟩ := exists_modelFunction_ne K hpq
      let a : ℝ := (f p - f q) / (φ p - φ q)
      let b : ℝ := f p - a * φ p
      let g : C(X.BerkovichAnalytification K, ℝ) := a • φ + ContinuousMap.const _ b
      have hg_L : g ∈ L := hadd_L _ (hsmul_L a (subset_closure hφ)) _ (hconst_L b)
      refine ⟨g, hg_L, ?_, ?_⟩
      · simp [g, b]
      · have hne : φ p - φ q ≠ 0 := sub_ne_zero.mpr hφ_ne
        simp only [g, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply,
          smul_eq_mul, a, b]
        field_simp [hne]
        ring
  have hcl : closure L = ⊤ := ContinuousMap.sublattice_closure_eq_top L hne_L hinf_L hsup_L hsep_L
  rw [closure_closure] at hcl
  exact dense_iff_closure_eq.mpr hcl

end StoneWeierstrassDensity

end AlgebraicGeometry
