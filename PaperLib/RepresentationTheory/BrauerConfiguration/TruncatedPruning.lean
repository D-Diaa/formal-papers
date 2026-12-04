module

public import PaperLib.RepresentationTheory.BrauerConfiguration.ProjectiveHeart

/-!
# Truncated-Angle Pruning for Brauer Configuration Algebras

This module formalizes Green–Schroll's truncated-angle pruning theorem (*Brauer configuration
algebras: A generalization of Brauer graph algebras*, Bull. Sci. Math. 141 (2017), 539–572,
Proposition 2.7): whenever every polygon $U \in \Gamma_1$ of a Brauer configuration $\Gamma$ on
$H$ contains at least two distinct non-truncated angles, restricting $\Gamma$ to the subtype
`{h : H // ¬ Γ.IsTruncated (Γ.s h)}` produces a canonical Brauer configuration
`BrauerConfiguration.pruneTruncated` with zero truncated vertices, preserving nondegeneracy,
connectedness, and polygons, and inducing a canonical $k$-algebra isomorphism
`(Γ.pruneTruncated hpoly).BrauerAlgebra k ≃ₐ[k] Γ.BrauerAlgebra k` over every commutative ring $k$.

## Main declarations

- `BrauerConfiguration.pruneTruncated`, `BrauerConfiguration.pruneTruncated_def`,
  `BrauerConfiguration.pruneTruncated_σ_coe`, `BrauerConfiguration.pruneTruncated_m_s`,
  `BrauerConfiguration.pruneTruncated_valency_s`,
  `BrauerConfiguration.pruneTruncated_specialCycleLength`.
- `BrauerConfiguration.not_isTruncated_pruneTruncated`,
  `BrauerConfiguration.instIsNondegeneratePruneTruncated`,
  `BrauerConfiguration.isConnected_pruneTruncated_iff`,
  `BrauerConfiguration.instIsConnectedPruneTruncated`.
- `BrauerConfiguration.pruneTruncatedPolygonEquiv`,
  `BrauerConfiguration.pruneTruncatedPolygonEquiv_polygonOf`,
  `BrauerConfiguration.pruneTruncatedPrefunctor`,
  `BrauerConfiguration.fromPruneTruncatedPrefunctor`.
- `BrauerConfiguration.pruneTruncatedBrauerAlgEquiv`,
  `BrauerConfiguration.pruneTruncatedBrauerAlgEquiv_vertexIdem`,
  `BrauerConfiguration.pruneTruncatedBrauerAlgEquiv_arrowElem`,
  `BrauerConfiguration.pruneTruncatedBrauerAlgEquiv_symm_vertexIdem`,
  `BrauerConfiguration.pruneTruncatedBrauerAlgEquiv_symm_arrowElem`.
- `BrauerConfiguration.exists_isTruncated_and_pruneTruncatedBrauerAlgEquiv_rat`.
-/

public section

namespace BrauerConfiguration

open TauCeti TauCeti.PathAlgebra TauCeti.Quiver

section TruncatedPruning

variable {H : Type*} (Γ : BrauerConfiguration H)

/-- Restriction of the vertex-orbit permutation $\Gamma.\sigma$ to non-truncated angles. -/
@[expose] def pruneTruncatedPerm : Equiv.Perm {h : H // ¬ Γ.IsTruncated (Γ.s h)} where
  toFun h := ⟨Γ.σ h.1, Γ.not_isTruncated_σ h.2⟩
  invFun h := ⟨Γ.σ.symm h.1, by rw [Γ.s_σ_symm]; exact h.2⟩
  left_inv h := Subtype.ext (Γ.σ.symm_apply_apply h.1)
  right_inv h := Subtype.ext (Γ.σ.apply_symm_apply h.1)

private lemma coe_pruneTruncatedPerm_pow (k : ℕ) (h : {h : H // ¬ Γ.IsTruncated (Γ.s h)}) :
    ((pruneTruncatedPerm Γ ^ k) h : H) = (Γ.σ ^ k) h.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
    exact congrArg Γ.σ ih

private lemma coe_pruneTruncatedPerm_zpow (z : ℤ) (h : {h : H // ¬ Γ.IsTruncated (Γ.s h)}) :
    ((pruneTruncatedPerm Γ ^ z) h : H) = (Γ.σ ^ z) h.1 := by
  rcases z with k | k
  · exact coe_pruneTruncatedPerm_pow Γ k h
  · rw [zpow_negSucc, zpow_negSucc]
    let τ' := pruneTruncatedPerm Γ ^ (k + 1)
    let τ := Γ.σ ^ (k + 1)
    have hpow := coe_pruneTruncatedPerm_pow Γ (k + 1) (τ'.symm h)
    change (τ' (τ'.symm h) : H) = τ (τ'.symm h).1 at hpow
    rw [Equiv.apply_symm_apply] at hpow
    exact (τ.symm_apply_eq.mpr hpow).symm

lemma sameCycle_pruneTruncatedPerm_iff {h₁ h₂ : {h : H // ¬ Γ.IsTruncated (Γ.s h)}} :
    (pruneTruncatedPerm Γ).SameCycle h₁ h₂ ↔ Γ.σ.SameCycle h₁.1 h₂.1 :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨z, by rw [← coe_pruneTruncatedPerm_zpow Γ z h₁, hz]⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, Subtype.ext (by rw [coe_pruneTruncatedPerm_zpow Γ z h₁, hz])⟩⟩

/-- **Truncated-angle pruning** $\Gamma.\mathrm{pruneTruncated}\ h_{\mathrm{poly}}$: given that
every polygon $U \in \Gamma_1$ contains at least two distinct non-truncated angles, restricting
$\Gamma$ to `{h : H // ¬ Γ.IsTruncated (Γ.s h)}` yields a canonical `BrauerConfiguration` with zero
truncated vertices. -/
@[expose] noncomputable def pruneTruncated
    (hpoly : ∀ U : Γ.Polygon, ∃ h₁ h₂ : H,
      h₁ ≠ h₂ ∧ Γ.polygonOf h₁ = U ∧ Γ.polygonOf h₂ = U ∧
        ¬ Γ.IsTruncated (Γ.s h₁) ∧ ¬ Γ.IsTruncated (Γ.s h₂)) :
    BrauerConfiguration {h : H // ¬ Γ.IsTruncated (Γ.s h)} where
  σ := pruneTruncatedPerm Γ
  ψ := Γ.ψ.comap Subtype.val
  m := Quotient.lift (fun h : {h : H // ¬ Γ.IsTruncated (Γ.s h)} ↦ Γ.m (Γ.s h.1))
    fun _ _ hsc ↦ congrArg Γ.m ((Γ.s_eq_iff).mpr ((sameCycle_pruneTruncatedPerm_iff Γ).mp hsc))
  nonempty_angle :=
    let ⟨U₀⟩ := Γ.polygon_nonempty
    let ⟨h₁, _, _, _, _, ht₁, _⟩ := hpoly U₀
    ⟨⟨h₁, ht₁⟩⟩
  m_pos w := by
    obtain ⟨h, rfl⟩ := Quotient.mk_surjective w
    exact Γ.m_pos (Γ.s h.1)
  exists_ne_ψ h := by
    obtain ⟨h₁, h₂, hne, hp₁, hp₂, ht₁, ht₂⟩ := hpoly (Γ.polygonOf h.1)
    by_cases hh₁ : h₁ = h.1
    · refine ⟨⟨h₂, ht₂⟩, fun hc ↦ hne (hh₁.trans (congrArg Subtype.val hc).symm), ?_⟩
      exact (Γ.polygonOf_eq_iff).mp hp₂.symm
    · refine ⟨⟨h₁, ht₁⟩, fun hc ↦ hh₁ (congrArg Subtype.val hc), ?_⟩
      exact (Γ.polygonOf_eq_iff).mp hp₁.symm

section PruneTruncatedProperties

variable (hpoly : ∀ U : Γ.Polygon, ∃ h₁ h₂ : H,
  h₁ ≠ h₂ ∧ Γ.polygonOf h₁ = U ∧ Γ.polygonOf h₂ = U ∧
    ¬ Γ.IsTruncated (Γ.s h₁) ∧ ¬ Γ.IsTruncated (Γ.s h₂))

/-- Definitional characterization of the polygon setoid of `BrauerConfiguration.pruneTruncated`. -/
theorem pruneTruncated_def :
    (Γ.pruneTruncated hpoly).ψ = Γ.ψ.comap Subtype.val :=
  rfl

/-- Underlying angle action of `(Γ.pruneTruncated hpoly).σ`. -/
@[simp, grind =]
theorem pruneTruncated_σ_coe (h : {h : H // ¬ Γ.IsTruncated (Γ.s h)}) :
    ((Γ.pruneTruncated hpoly).σ h : H) = Γ.σ h.1 :=
  rfl

/-- Vertex multiplicity of `Γ.pruneTruncated hpoly` at `s h` agrees with `Γ.m (Γ.s h.1)`. -/
@[simp, grind =]
theorem pruneTruncated_m_s (h : {h : H // ¬ Γ.IsTruncated (Γ.s h)}) :
    (Γ.pruneTruncated hpoly).m ((Γ.pruneTruncated hpoly).s h) = Γ.m (Γ.s h.1) :=
  rfl

private lemma pruneTruncated_σ_pow_coe (k : ℕ) (h : {h : H // ¬ Γ.IsTruncated (Γ.s h)}) :
    (((Γ.pruneTruncated hpoly).σ ^ k) h : H) = (Γ.σ ^ k) h.1 :=
  coe_pruneTruncatedPerm_pow Γ k h

/-- Vertex valency of `Γ.pruneTruncated hpoly` at `s h` agrees with `Γ.valency (Γ.s h.1)`. -/
theorem pruneTruncated_valency_s (h : {h : H // ¬ Γ.IsTruncated (Γ.s h)}) :
    (Γ.pruneTruncated hpoly).valency ((Γ.pruneTruncated hpoly).s h) = Γ.valency (Γ.s h.1) := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine ((Γ.pruneTruncated hpoly).σ_pow_apply_eq_self_iff h (Γ.valency (Γ.s h.1))).mp
      (Subtype.ext ?_)
    rw [pruneTruncated_σ_pow_coe Γ hpoly, Γ.σ_pow_valency_apply]
  · refine (Γ.σ_pow_apply_eq_self_iff h.1
      ((Γ.pruneTruncated hpoly).valency ((Γ.pruneTruncated hpoly).s h))).mp ?_
    rw [← pruneTruncated_σ_pow_coe Γ hpoly, (Γ.pruneTruncated hpoly).σ_pow_valency_apply]

/-- Angle period of `Γ.pruneTruncated hpoly` at `h` agrees with `Γ.anglePeriod h.1`. -/
@[simp, grind =]
theorem pruneTruncated_anglePeriod (h : {h : H // ¬ Γ.IsTruncated (Γ.s h)}) :
    (Γ.pruneTruncated hpoly).anglePeriod h = Γ.anglePeriod h.1 := by
  simpa only [valency_s] using Γ.pruneTruncated_valency_s hpoly h

/-- Special cycle length of `Γ.pruneTruncated hpoly` at `h` agrees with
`Γ.specialCycleLength h.1`. -/
theorem pruneTruncated_specialCycleLength (h : {h : H // ¬ Γ.IsTruncated (Γ.s h)}) :
    (Γ.pruneTruncated hpoly).specialCycleLength h = Γ.specialCycleLength h.1 := by
  rw [specialCycleLength_apply, specialCycleLength_apply, pruneTruncated_m_s,
    pruneTruncated_valency_s]

/-- **Every vertex of `Γ.pruneTruncated hpoly` is non-truncated**. -/
theorem not_isTruncated_pruneTruncated (w : (Γ.pruneTruncated hpoly).Vertex) :
    ¬ (Γ.pruneTruncated hpoly).IsTruncated w := by
  obtain ⟨h, rfl⟩ := (Γ.pruneTruncated hpoly).s_surjective w
  rw [isTruncated_iff, pruneTruncated_m_s, pruneTruncated_valency_s, ← Γ.isTruncated_iff]
  exact h.2

/-- `Γ.pruneTruncated hpoly` is automatically nondegenerate. -/
instance instIsNondegeneratePruneTruncated : (Γ.pruneTruncated hpoly).IsNondegenerate :=
  isNondegenerate_of_forall_not_isTruncated _ (Γ.not_isTruncated_pruneTruncated hpoly)

/-- `Γ.pruneTruncated hpoly` is connected if and only if $\Gamma$ is connected. -/
theorem isConnected_pruneTruncated_iff :
    (Γ.pruneTruncated hpoly).IsConnected ↔ Γ.IsConnected := by
  classical
  let ρ : H → {h : H // ¬ Γ.IsTruncated (Γ.s h)} := fun a ↦
    if ha : ¬ Γ.IsTruncated (Γ.s a) then ⟨a, ha⟩
    else ⟨(hpoly (Γ.polygonOf a)).choose, (hpoly (Γ.polygonOf a)).choose_spec.choose_spec.2.2.2.1⟩
  have hρ_pol : ∀ a : H, Γ.polygonOf (ρ a).1 = Γ.polygonOf a := fun a ↦ by
    dsimp only [ρ]
    by_cases ha : ¬ Γ.IsTruncated (Γ.s a)
    · rw [dite_eq_left ha]
    · rw [dite_eq_right ha]
      exact (hpoly (Γ.polygonOf a)).choose_spec.choose_spec.2.1
  have hρ_coe : ∀ x : {h : H // ¬ Γ.IsTruncated (Γ.s h)}, ρ x.1 = x := fun x ↦ by
    dsimp only [ρ]
    exact dite_eq_left x.2
  rw [isConnected_iff, isConnected_iff]
  constructor
  · intro hconn' a b
    have hstep_fwd : ∀ {x y : {h : H // ¬ Γ.IsTruncated (Γ.s h)}},
        (Γ.pruneTruncated hpoly).AngleStep x y → Γ.AngleStep x.1 y.1 := by
      rintro x y (hs | hp)
      · exact Or.inl ((Γ.s_eq_iff).mpr
          ((sameCycle_pruneTruncatedPerm_iff Γ).mp (((Γ.pruneTruncated hpoly).s_eq_iff).mp hs)))
      · exact Or.inr ((Γ.polygonOf_eq_iff).mpr
          (((Γ.pruneTruncated hpoly).polygonOf_eq_iff).mp hp))
    have hmid : Relation.ReflTransGen Γ.AngleStep (ρ a).1 (ρ b).1 := by
      have hc := hconn' (ρ a) (ρ b)
      have hchain : ∀ {u v : {h : H // ¬ Γ.IsTruncated (Γ.s h)}},
          Relation.ReflTransGen (Γ.pruneTruncated hpoly).AngleStep u v →
          Relation.ReflTransGen Γ.AngleStep u.1 v.1 := by
        intro u v huv
        induction huv with
        | refl => exact .refl
        | tail _ hst ih => exact ih.tail (hstep_fwd hst)
      exact hchain hc
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (Or.inr (hρ_pol a).symm))
      (Relation.ReflTransGen.trans hmid (Relation.ReflTransGen.single (Or.inr (hρ_pol b))))
  · intro hconn x y
    have hstep_back : ∀ {a b : H}, Γ.AngleStep a b →
        Relation.ReflTransGen (Γ.pruneTruncated hpoly).AngleStep (ρ a) (ρ b) := by
      rintro a b (hs | hp)
      · by_cases ha : ¬ Γ.IsTruncated (Γ.s a)
        · have hb : ¬ Γ.IsTruncated (Γ.s b) := hs ▸ ha
          have hρa : ρ a = ⟨a, ha⟩ := dite_eq_left ha
          have hρb : ρ b = ⟨b, hb⟩ := dite_eq_left hb
          rw [hρa, hρb]
          exact .single (Or.inl (((Γ.pruneTruncated hpoly).s_eq_iff).mpr
            ((sameCycle_pruneTruncatedPerm_iff Γ).mpr ((Γ.s_eq_iff).mp hs))))
        · push Not at ha
          obtain rfl : a = b := (Γ.s_eq_iff_eq_of_isTruncated ha).mp hs
          exact .refl
      · refine .single (Or.inr (((Γ.pruneTruncated hpoly).polygonOf_eq_iff).mpr ?_))
        exact (Γ.polygonOf_eq_iff).mp ((hρ_pol a).trans (hp.trans (hρ_pol b).symm))
    have hchain : ∀ {a b : H}, Relation.ReflTransGen Γ.AngleStep a b →
        Relation.ReflTransGen (Γ.pruneTruncated hpoly).AngleStep (ρ a) (ρ b) := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hst ih => exact ih.trans (hstep_back hst)
    simpa only [hρ_coe] using hchain (hconn x.1 y.1)

/-- Typeclass propagation of `IsConnected` to `Γ.pruneTruncated hpoly`. -/
instance instIsConnectedPruneTruncated [Γ.IsConnected] :
    (Γ.pruneTruncated hpoly).IsConnected :=
  (Γ.isConnected_pruneTruncated_iff hpoly).mpr inferInstance

/-- Canonical bijection between polygons of `Γ.pruneTruncated hpoly` and polygons of $\Gamma$. -/
@[expose] noncomputable def pruneTruncatedPolygonEquiv :
    (Γ.pruneTruncated hpoly).Polygon ≃ Γ.Polygon where
  toFun := Quotient.lift (fun h : {h : H // ¬ Γ.IsTruncated (Γ.s h)} ↦ Γ.polygonOf h.1)
    fun _ _ hψ ↦ (Γ.polygonOf_eq_iff).mpr hψ
  invFun U := (Γ.pruneTruncated hpoly).polygonOf
    ⟨(hpoly U).choose, (hpoly U).choose_spec.choose_spec.2.2.2.1⟩
  left_inv U' := by
    obtain ⟨h, rfl⟩ := (Γ.pruneTruncated hpoly).exists_polygonOf_eq U'
    exact ((Γ.pruneTruncated hpoly).polygonOf_eq_iff).mpr
      ((Γ.polygonOf_eq_iff).mp (hpoly (Γ.polygonOf h.1)).choose_spec.choose_spec.2.1)
  right_inv U := (hpoly U).choose_spec.choose_spec.2.1

/-- Evaluation of `BrauerConfiguration.pruneTruncatedPolygonEquiv` on `polygonOf h`. -/
@[simp, grind =]
theorem pruneTruncatedPolygonEquiv_polygonOf (h : {h : H // ¬ Γ.IsTruncated (Γ.s h)}) :
    Γ.pruneTruncatedPolygonEquiv hpoly ((Γ.pruneTruncated hpoly).polygonOf h) =
      Γ.polygonOf h.1 :=
  rfl

/-- Forward quiver prefunctor from the pruned Brauer quiver of `Γ.pruneTruncated hpoly` to the
pruned Brauer quiver of $\Gamma$. -/
@[expose] noncomputable def pruneTruncatedPrefunctor :
    (Γ.pruneTruncated hpoly).QuiverVertex ⥤q Γ.QuiverVertex where
  obj u' := ⟨Γ.pruneTruncatedPolygonEquiv hpoly u'.polygon⟩
  map α' :=
    { angle := α'.angle.1
      not_isTruncated := α'.angle.2
      source_eq := QuiverVertex.ext <| by
        have hs := congrArg QuiverVertex.polygon α'.source_eq
        simpa [qVertex_polygon] using congrArg (Γ.pruneTruncatedPolygonEquiv hpoly) hs
      target_eq := QuiverVertex.ext <| by
        have ht := congrArg QuiverVertex.polygon α'.target_eq
        simpa [qVertex_polygon] using congrArg (Γ.pruneTruncatedPolygonEquiv hpoly) ht }

/-- Inverse quiver prefunctor from the pruned Brauer quiver of $\Gamma$ to the pruned Brauer quiver
of `Γ.pruneTruncated hpoly`. -/
@[expose] noncomputable def fromPruneTruncatedPrefunctor :
    Γ.QuiverVertex ⥤q (Γ.pruneTruncated hpoly).QuiverVertex where
  obj u := ⟨(Γ.pruneTruncatedPolygonEquiv hpoly).symm u.polygon⟩
  map α :=
    { angle := ⟨α.angle, α.not_isTruncated⟩
      not_isTruncated := Γ.not_isTruncated_pruneTruncated hpoly _
      source_eq := QuiverVertex.ext <| (Γ.pruneTruncatedPolygonEquiv hpoly).injective <| by
        simpa [qVertex_polygon] using congrArg QuiverVertex.polygon α.source_eq
      target_eq := QuiverVertex.ext <| (Γ.pruneTruncatedPolygonEquiv hpoly).injective <| by
        simpa [qVertex_polygon] using congrArg QuiverVertex.polygon α.target_eq }

private lemma bijective_pruneTruncatedPrefunctor_obj :
    Function.Bijective (Γ.pruneTruncatedPrefunctor hpoly).obj :=
  ⟨fun _ _ h ↦ QuiverVertex.ext
      ((Γ.pruneTruncatedPolygonEquiv hpoly).injective (congrArg QuiverVertex.polygon h)),
    fun u ↦ ⟨⟨(Γ.pruneTruncatedPolygonEquiv hpoly).symm u.polygon⟩,
      QuiverVertex.ext ((Γ.pruneTruncatedPolygonEquiv hpoly).apply_symm_apply u.polygon)⟩⟩

private lemma bijective_fromPruneTruncatedPrefunctor_obj :
    Function.Bijective (Γ.fromPruneTruncatedPrefunctor hpoly).obj :=
  ⟨fun _ _ h ↦ QuiverVertex.ext
      ((Γ.pruneTruncatedPolygonEquiv hpoly).symm.injective (congrArg QuiverVertex.polygon h)),
    fun u' ↦ ⟨⟨Γ.pruneTruncatedPolygonEquiv hpoly u'.polygon⟩,
      QuiverVertex.ext ((Γ.pruneTruncatedPolygonEquiv hpoly).symm_apply_apply u'.polygon)⟩⟩

private lemma toTotalList_mapTotalPath {Q R : Type*} [Quiver Q] [Quiver R] (φ : Q ⥤q R)
    (x : TotalPath Q) :
    (φ.mapTotalPath x).toTotalList =
      x.toTotalList.map (fun τ ↦ ⟨φ.obj τ.left, φ.obj τ.right, φ.map τ.hom⟩) := by
  rcases x with ⟨u, v, p⟩
  rw [Prefunctor.mapTotalPath_mk, TotalPath.toTotalList_mk, TotalPath.toTotalList_mk]
  induction p with
  | nil => simp [Prefunctor.mapPath_nil]
  | cons p e ih => simp [Prefunctor.mapPath_cons, ih]

private lemma total_eq_of_angle_eq {A : Type*} (Γ₀ : BrauerConfiguration A)
    {τ₁ τ₂ : Quiver.Total Γ₀.QuiverVertex} (h : τ₁.hom.angle = τ₂.hom.angle) : τ₁ = τ₂ :=
  Γ₀.arrowTotalEquiv.injective (Subtype.ext h)

private lemma mapTotalPath_from_comp_to (x : TotalPath (Γ.pruneTruncated hpoly).QuiverVertex) :
    (Γ.fromPruneTruncatedPrefunctor hpoly).mapTotalPath
      ((Γ.pruneTruncatedPrefunctor hpoly).mapTotalPath x) = x := by
  refine TotalPath.ext_of_source_toTotalList ?_ ?_
  · rcases x with ⟨⟨U'⟩, _, _⟩
    simp [Prefunctor.mapTotalPath_mk, pruneTruncatedPrefunctor, fromPruneTruncatedPrefunctor]
  · rw [toTotalList_mapTotalPath, toTotalList_mapTotalPath, List.map_map]
    conv_rhs => rw [← List.map_id x.toTotalList]
    refine List.map_congr_left fun τ _ ↦ total_eq_of_angle_eq (Γ.pruneTruncated hpoly) ?_
    rfl

private lemma mapTotalPath_to_comp_from (y : TotalPath Γ.QuiverVertex) :
    (Γ.pruneTruncatedPrefunctor hpoly).mapTotalPath
      ((Γ.fromPruneTruncatedPrefunctor hpoly).mapTotalPath y) = y := by
  refine TotalPath.ext_of_source_toTotalList ?_ ?_
  · rcases y with ⟨⟨U⟩, _, _⟩
    simp [Prefunctor.mapTotalPath_mk, pruneTruncatedPrefunctor, fromPruneTruncatedPrefunctor]
  · rw [toTotalList_mapTotalPath, toTotalList_mapTotalPath, List.map_map]
    conv_rhs => rw [← List.map_id y.toTotalList]
    refine List.map_congr_left fun τ _ ↦ total_eq_of_angle_eq Γ ?_
    rfl

private lemma mapTotalPath_pruneTruncatedPrefunctor_orbitTotalPath
    (h : {h : H // ¬ Γ.IsTruncated (Γ.s h)})
    (ht' : ¬ (Γ.pruneTruncated hpoly).IsTruncated ((Γ.pruneTruncated hpoly).s h)) (m : ℕ) :
    (Γ.pruneTruncatedPrefunctor hpoly).mapTotalPath
      ((Γ.pruneTruncated hpoly).orbitTotalPath h ht' m) =
      Γ.orbitTotalPath h.1 h.2 m := by
  refine TotalPath.ext_of_source_toTotalList ?_ ?_
  · rw [orbitTotalPath_def, Prefunctor.mapTotalPath_mk, orbitTotalPath_fst]
    rfl
  · rw [toTotalList_mapTotalPath, toTotalList_orbitTotalPath, toTotalList_orbitTotalPath,
      List.map_ofFn]
    refine congrArg List.ofFn (funext fun i ↦ total_eq_of_angle_eq Γ ?_)
    exact pruneTruncated_σ_pow_coe Γ hpoly i h

private lemma mapTotalPath_fromPruneTruncatedPrefunctor_orbitTotalPath
    (h₀ : H) (ht₀ : ¬ Γ.IsTruncated (Γ.s h₀)) (m : ℕ) :
    (Γ.fromPruneTruncatedPrefunctor hpoly).mapTotalPath (Γ.orbitTotalPath h₀ ht₀ m) =
      (Γ.pruneTruncated hpoly).orbitTotalPath ⟨h₀, ht₀⟩
        (Γ.not_isTruncated_pruneTruncated hpoly _) m := by
  rw [← mapTotalPath_pruneTruncatedPrefunctor_orbitTotalPath Γ hpoly ⟨h₀, ht₀⟩
    (Γ.not_isTruncated_pruneTruncated hpoly _) m, mapTotalPath_from_comp_to]

section AlgebraIso

variable (k : Type*) [CommRing k] [Finite H]

private noncomputable def pruneTruncatedPathAlgHom :
    pathAlgebra k (Γ.pruneTruncated hpoly).QuiverVertex →ₐ[k] pathAlgebra k Γ.QuiverVertex :=
  PathAlgebra.mapAlgHom k (Γ.pruneTruncatedPrefunctor hpoly)
    (bijective_pruneTruncatedPrefunctor_obj Γ hpoly)

private noncomputable def fromPruneTruncatedPathAlgHom :
    pathAlgebra k Γ.QuiverVertex →ₐ[k] pathAlgebra k (Γ.pruneTruncated hpoly).QuiverVertex :=
  PathAlgebra.mapAlgHom k (Γ.fromPruneTruncatedPrefunctor hpoly)
    (bijective_fromPruneTruncatedPrefunctor_obj Γ hpoly)

private lemma fromPruneTruncatedPathAlgHom_comp_pruneTruncatedPathAlgHom :
    (fromPruneTruncatedPathAlgHom Γ hpoly k).comp (pruneTruncatedPathAlgHom Γ hpoly k) =
      AlgHom.id k _ := by
  refine PathAlgebra.algHom_ext k fun x ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.id_apply, pruneTruncatedPathAlgHom, fromPruneTruncatedPathAlgHom,
    PathAlgebra.mapAlgHom_ofPath, PathAlgebra.mapAlgHom_ofPath, mapTotalPath_from_comp_to]

private lemma pruneTruncatedPathAlgHom_comp_fromPruneTruncatedPathAlgHom :
    (pruneTruncatedPathAlgHom Γ hpoly k).comp (fromPruneTruncatedPathAlgHom Γ hpoly k) =
      AlgHom.id k _ := by
  refine PathAlgebra.algHom_ext k fun y ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.id_apply, pruneTruncatedPathAlgHom, fromPruneTruncatedPathAlgHom,
    PathAlgebra.mapAlgHom_ofPath, PathAlgebra.mapAlgHom_ofPath, mapTotalPath_to_comp_from]

private lemma pruneTruncatedPathAlgHom_mem_brauerIdeal
    {x : pathAlgebra k (Γ.pruneTruncated hpoly).QuiverVertex}
    (hx : x ∈ (Γ.pruneTruncated hpoly).brauerIdeal k) :
    pruneTruncatedPathAlgHom Γ hpoly k x ∈ Γ.brauerIdeal k := by
  let φ : pathAlgebra k (Γ.pruneTruncated hpoly).QuiverVertex →ₐ[k] Γ.BrauerAlgebra k :=
    (Γ.mkQBrauerAlgebra k).comp (pruneTruncatedPathAlgHom Γ hpoly k)
  rw [← Γ.mkQBrauerAlgebra_eq_zero_iff k]
  refine (TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff
    (s := (Γ.pruneTruncated hpoly).brauerRelationSet k)
    (H := (RingHom.ker φ.toRingHom).toAddSubgroup)).mpr (fun a r hr b ↦ ?_)
    (TwoSidedIdeal.mem_asIdeal.mp hx)
  change φ (a * r * b) = 0
  rw [map_mul, map_mul]
  suffices hr0 : φ r = 0 by rw [hr0, mul_zero, zero_mul]
  change Γ.mkQBrauerAlgebra k (pruneTruncatedPathAlgHom Γ hpoly k r) = 0
  rw [Γ.mkQBrauerAlgebra_eq_zero_iff k]
  rcases hr with (⟨h, h', ht, ht', hp, rfl⟩ | ⟨h, ht, rfl⟩) | ⟨u, m, v, α, β, hne, rfl⟩
  · rw [type1RelElem_def, map_sub, specialCycleElem_def, specialCycleElem_def,
      specialCycleTotalPath_def, specialCycleTotalPath_def, pruneTruncatedPathAlgHom,
      PathAlgebra.mapAlgHom_ofPath, PathAlgebra.mapAlgHom_ofPath,
      mapTotalPath_pruneTruncatedPrefunctor_orbitTotalPath,
      mapTotalPath_pruneTruncatedPrefunctor_orbitTotalPath,
      pruneTruncated_specialCycleLength, pruneTruncated_specialCycleLength]
    have hp₁ : Γ.polygonOf h.1 = Γ.polygonOf h'.1 :=
      congrArg (Γ.pruneTruncatedPolygonEquiv hpoly) hp
    exact Γ.type1RelElem_mem_brauerIdeal k h.2 h'.2 hp₁
  · rw [type2RelElem_def, specialCycleArrowTotalPath_def, pruneTruncatedPathAlgHom,
      PathAlgebra.mapAlgHom_ofPath, mapTotalPath_pruneTruncatedPrefunctor_orbitTotalPath,
      pruneTruncated_specialCycleLength]
    exact Γ.type2RelElem_mem_brauerIdeal k h.1 h.2
  · rw [type3RelElem_eq_mul, map_mul, pruneTruncatedPathAlgHom, PathAlgebra.mapAlgHom_ofArrow,
      PathAlgebra.mapAlgHom_ofArrow, ← Γ.type3RelElem_eq_mul k]
    refine Γ.type3RelElem_mem_brauerIdeal k _ _ fun heq ↦ hne (Subtype.ext ?_)
    exact heq

private lemma fromPruneTruncatedPathAlgHom_mem_brauerIdeal
    {y : pathAlgebra k Γ.QuiverVertex} (hy : y ∈ Γ.brauerIdeal k) :
    fromPruneTruncatedPathAlgHom Γ hpoly k y ∈ (Γ.pruneTruncated hpoly).brauerIdeal k := by
  let ψ : pathAlgebra k Γ.QuiverVertex →ₐ[k] (Γ.pruneTruncated hpoly).BrauerAlgebra k :=
    ((Γ.pruneTruncated hpoly).mkQBrauerAlgebra k).comp (fromPruneTruncatedPathAlgHom Γ hpoly k)
  rw [← (Γ.pruneTruncated hpoly).mkQBrauerAlgebra_eq_zero_iff k]
  refine (TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff
    (s := Γ.brauerRelationSet k)
    (H := (RingHom.ker ψ.toRingHom).toAddSubgroup)).mpr (fun a r hr b ↦ ?_)
    (TwoSidedIdeal.mem_asIdeal.mp hy)
  change ψ (a * r * b) = 0
  rw [map_mul, map_mul]
  suffices hr0 : ψ r = 0 by rw [hr0, mul_zero, zero_mul]
  change (Γ.pruneTruncated hpoly).mkQBrauerAlgebra k (fromPruneTruncatedPathAlgHom Γ hpoly k r) = 0
  rw [(Γ.pruneTruncated hpoly).mkQBrauerAlgebra_eq_zero_iff k]
  rcases hr with (⟨h, h', ht, ht', hp, rfl⟩ | ⟨h, ht, rfl⟩) | ⟨u, m, v, α, β, hne, rfl⟩
  · rw [type1RelElem_def, map_sub, specialCycleElem_def, specialCycleElem_def,
      specialCycleTotalPath_def, specialCycleTotalPath_def, fromPruneTruncatedPathAlgHom,
      PathAlgebra.mapAlgHom_ofPath, PathAlgebra.mapAlgHom_ofPath,
      mapTotalPath_fromPruneTruncatedPrefunctor_orbitTotalPath,
      mapTotalPath_fromPruneTruncatedPrefunctor_orbitTotalPath,
      ← pruneTruncated_specialCycleLength Γ hpoly ⟨h, ht⟩,
      ← pruneTruncated_specialCycleLength Γ hpoly ⟨h', ht'⟩]
    have hp' : (Γ.pruneTruncated hpoly).polygonOf ⟨h, ht⟩ =
        (Γ.pruneTruncated hpoly).polygonOf ⟨h', ht'⟩ :=
      (Γ.pruneTruncatedPolygonEquiv hpoly).injective hp
    exact (Γ.pruneTruncated hpoly).type1RelElem_mem_brauerIdeal k _ _ hp'
  · rw [type2RelElem_def, specialCycleArrowTotalPath_def, fromPruneTruncatedPathAlgHom,
      PathAlgebra.mapAlgHom_ofPath, mapTotalPath_fromPruneTruncatedPrefunctor_orbitTotalPath,
      ← pruneTruncated_specialCycleLength Γ hpoly ⟨h, ht⟩]
    exact (Γ.pruneTruncated hpoly).type2RelElem_mem_brauerIdeal k ⟨h, ht⟩ _
  · rw [type3RelElem_eq_mul, map_mul, fromPruneTruncatedPathAlgHom, PathAlgebra.mapAlgHom_ofArrow,
      PathAlgebra.mapAlgHom_ofArrow, ← (Γ.pruneTruncated hpoly).type3RelElem_eq_mul k]
    refine (Γ.pruneTruncated hpoly).type3RelElem_mem_brauerIdeal k _ _ fun heq ↦ hne ?_
    exact congrArg Subtype.val heq

/-- **Truncated-angle pruning algebra isomorphism**: over any commutative ring $k$ and finite angle
type $H$, pruning all truncated angles induces a canonical $k$-algebra isomorphism
$(\Gamma.\mathrm{pruneTruncated}\ h_{\mathrm{poly}}).\mathrm{BrauerAlgebra}\ k \simeqₐ[k]
\Gamma.\mathrm{BrauerAlgebra}\ k$. -/
noncomputable def pruneTruncatedBrauerAlgEquiv :
    (Γ.pruneTruncated hpoly).BrauerAlgebra k ≃ₐ[k] Γ.BrauerAlgebra k :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ ((Γ.pruneTruncated hpoly).brauerIdeal k)
      ((Γ.mkQBrauerAlgebra k).comp (pruneTruncatedPathAlgHom Γ hpoly k))
      fun _ hx ↦ (Γ.mkQBrauerAlgebra_eq_zero_iff k).mpr
        (pruneTruncatedPathAlgHom_mem_brauerIdeal Γ hpoly k hx))
    (Ideal.Quotient.liftₐ (Γ.brauerIdeal k)
      (((Γ.pruneTruncated hpoly).mkQBrauerAlgebra k).comp (fromPruneTruncatedPathAlgHom Γ hpoly k))
      fun _ hy ↦ ((Γ.pruneTruncated hpoly).mkQBrauerAlgebra_eq_zero_iff k).mpr
        (fromPruneTruncatedPathAlgHom_mem_brauerIdeal Γ hpoly k hy))
    (AlgHom.ext fun y ↦ by
      obtain ⟨f, rfl⟩ := Γ.mkQBrauerAlgebra_surjective k y
      change Γ.mkQBrauerAlgebra k
        (((pruneTruncatedPathAlgHom Γ hpoly k).comp (fromPruneTruncatedPathAlgHom Γ hpoly k)) f) =
          (AlgHom.id k _) ((Γ.mkQBrauerAlgebra k) f)
      rw [pruneTruncatedPathAlgHom_comp_fromPruneTruncatedPathAlgHom, AlgHom.id_apply,
        AlgHom.id_apply])
    (AlgHom.ext fun x ↦ by
      obtain ⟨f, rfl⟩ := (Γ.pruneTruncated hpoly).mkQBrauerAlgebra_surjective k x
      change (Γ.pruneTruncated hpoly).mkQBrauerAlgebra k
        (((fromPruneTruncatedPathAlgHom Γ hpoly k).comp (pruneTruncatedPathAlgHom Γ hpoly k)) f) =
          (AlgHom.id k _) (((Γ.pruneTruncated hpoly).mkQBrauerAlgebra k) f)
      rw [fromPruneTruncatedPathAlgHom_comp_pruneTruncatedPathAlgHom, AlgHom.id_apply,
        AlgHom.id_apply])

/-- `BrauerConfiguration.pruneTruncatedBrauerAlgEquiv` sends each polygon idempotent of
`Γ.pruneTruncated hpoly` to the corresponding polygon idempotent of $\Gamma$. -/
@[simp, grind =]
theorem pruneTruncatedBrauerAlgEquiv_vertexIdem (U' : (Γ.pruneTruncated hpoly).Polygon) :
    Γ.pruneTruncatedBrauerAlgEquiv hpoly k ((Γ.pruneTruncated hpoly).vertexIdem k U') =
      Γ.vertexIdem k (Γ.pruneTruncatedPolygonEquiv hpoly U') := by
  rw [vertexIdem_def, vertexIdem_def]
  change Γ.mkQBrauerAlgebra k (pruneTruncatedPathAlgHom Γ hpoly k (vertexIdempotent k ⟨U'⟩)) = _
  rw [pruneTruncatedPathAlgHom, PathAlgebra.mapAlgHom_vertexIdempotent]; rfl

/-- `BrauerConfiguration.pruneTruncatedBrauerAlgEquiv` sends each arrow coset of
`Γ.pruneTruncated hpoly` to the matching arrow coset of $\Gamma$. -/
@[simp, grind =]
theorem pruneTruncatedBrauerAlgEquiv_arrowElem
    (h : {h : H // ¬ Γ.IsTruncated (Γ.s h)})
    (ht' : ¬ (Γ.pruneTruncated hpoly).IsTruncated ((Γ.pruneTruncated hpoly).s h)) :
    Γ.pruneTruncatedBrauerAlgEquiv hpoly k ((Γ.pruneTruncated hpoly).arrowElem k h ht') =
      Γ.arrowElem k h.1 h.2 := by
  rw [← orbitElem_one, ← orbitElem_one, orbitElem_def, orbitElem_def]
  change Γ.mkQBrauerAlgebra k
    (pruneTruncatedPathAlgHom Γ hpoly k
      (ofPath ((Γ.pruneTruncated hpoly).orbitTotalPath h ht' 1))) = _
  rw [pruneTruncatedPathAlgHom, PathAlgebra.mapAlgHom_ofPath,
    mapTotalPath_pruneTruncatedPrefunctor_orbitTotalPath]

/-- Inverse action of `BrauerConfiguration.pruneTruncatedBrauerAlgEquiv` on polygon idempotents. -/
@[simp, grind =]
theorem pruneTruncatedBrauerAlgEquiv_symm_vertexIdem (U : Γ.Polygon) :
    (Γ.pruneTruncatedBrauerAlgEquiv hpoly k).symm (Γ.vertexIdem k U) =
      (Γ.pruneTruncated hpoly).vertexIdem k ((Γ.pruneTruncatedPolygonEquiv hpoly).symm U) := by
  apply (Γ.pruneTruncatedBrauerAlgEquiv hpoly k).injective
  rw [AlgEquiv.apply_symm_apply, pruneTruncatedBrauerAlgEquiv_vertexIdem,
    (Γ.pruneTruncatedPolygonEquiv hpoly).apply_symm_apply]

/-- Inverse action of `BrauerConfiguration.pruneTruncatedBrauerAlgEquiv` on arrow cosets. -/
@[simp, grind =]
theorem pruneTruncatedBrauerAlgEquiv_symm_arrowElem (h₀ : H) (ht₀ : ¬ Γ.IsTruncated (Γ.s h₀)) :
    (Γ.pruneTruncatedBrauerAlgEquiv hpoly k).symm (Γ.arrowElem k h₀ ht₀) =
      (Γ.pruneTruncated hpoly).arrowElem k ⟨h₀, ht₀⟩
        (Γ.not_isTruncated_pruneTruncated hpoly _) := by
  apply (Γ.pruneTruncatedBrauerAlgEquiv hpoly k).injective
  rw [AlgEquiv.apply_symm_apply, pruneTruncatedBrauerAlgEquiv_arrowElem]

end AlgebraIso

end PruneTruncatedProperties

end TruncatedPruning

section ConcreteWitness

/-- Non-vacuity witness for `BrauerConfiguration.pruneTruncated`: a connected $3$-gon Brauer
configuration on `Fin 3` with $\sigma = (0\;1)$ and $\mathfrak{m} \equiv 1$ simultaneously possesses
a truncated vertex (`s 2`) and two distinct non-truncated angles (`0 ≠ 1`) in its polygon, so
`pruneTruncated` non-trivially eliminates the truncated vertex while preserving the Brauer
configuration algebra over `ℚ`. -/
theorem exists_isTruncated_and_pruneTruncatedBrauerAlgEquiv_rat :
    ∃ (Γ : BrauerConfiguration (Fin 3))
      (hpoly : ∀ U : Γ.Polygon, ∃ h₁ h₂ : Fin 3,
        h₁ ≠ h₂ ∧ Γ.polygonOf h₁ = U ∧ Γ.polygonOf h₂ = U ∧
          ¬ Γ.IsTruncated (Γ.s h₁) ∧ ¬ Γ.IsTruncated (Γ.s h₂)),
      Γ.IsConnected ∧ (∃ w : Γ.Vertex, Γ.IsTruncated w) ∧
        (∀ w' : (Γ.pruneTruncated hpoly).Vertex, ¬ (Γ.pruneTruncated hpoly).IsTruncated w') ∧
        Nonempty ((Γ.pruneTruncated hpoly).BrauerAlgebra ℚ ≃ₐ[ℚ] Γ.BrauerAlgebra ℚ) := by
  let Γ : BrauerConfiguration (Fin 3) :=
    { σ := Equiv.swap 0 1
      ψ := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
      m := fun _ ↦ 1
      nonempty_angle := ⟨0⟩
      m_pos := fun _ ↦ Nat.zero_lt_one
      exists_ne_ψ := fun h ↦ ⟨h + 1, by fin_cases h <;> decide, trivial⟩ }
  have hnt0 : ¬ Γ.IsTruncated (Γ.s 0) :=
    BrauerConfiguration.not_isTruncated_of_apply_ne (by change Equiv.swap 0 1 0 ≠ 0; decide)
  have hnt1 : ¬ Γ.IsTruncated (Γ.s 1) :=
    BrauerConfiguration.not_isTruncated_of_apply_ne (by change Equiv.swap 0 1 1 ≠ 1; decide)
  have hpoly : ∀ U : Γ.Polygon, ∃ h₁ h₂ : Fin 3,
      h₁ ≠ h₂ ∧ Γ.polygonOf h₁ = U ∧ Γ.polygonOf h₂ = U ∧
        ¬ Γ.IsTruncated (Γ.s h₁) ∧ ¬ Γ.IsTruncated (Γ.s h₂) := fun U ↦ by
    obtain ⟨h, rfl⟩ := Γ.exists_polygonOf_eq U
    exact ⟨0, 1, by decide, (Γ.polygonOf_eq_iff).mpr trivial,
      (Γ.polygonOf_eq_iff).mpr trivial, hnt0, hnt1⟩
  have hconn : Γ.IsConnected :=
    ⟨fun _ _ ↦ Relation.ReflTransGen.single (Or.inr ((Γ.polygonOf_eq_iff).mpr trivial))⟩
  have htr2 : Γ.IsTruncated (Γ.s 2) := by
    rw [Γ.isTruncated_iff, show Γ.m (Γ.s 2) = 1 from rfl, one_mul,
      Γ.valency_eq_card_vertexFinset]
    have hset : Γ.vertexFinset (Γ.s 2) = {2} := by
      ext x
      simp only [Γ.mem_vertexFinset_iff, Finset.mem_singleton, Γ.s_eq_iff]
      refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hx ↦ hx ▸ Equiv.Perm.SameCycle.rfl⟩
      have hfix := Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (by decide : Γ.σ 2 = 2) (-z)
      have hz' := congrArg (Γ.σ ^ (-z)) hz
      simpa only [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Equiv.Perm.coe_one, id_eq, hfix] using hz'
    rw [hset, Finset.card_singleton]
  exact ⟨Γ, hpoly, hconn, ⟨Γ.s 2, htr2⟩, Γ.not_isTruncated_pruneTruncated hpoly,
    ⟨Γ.pruneTruncatedBrauerAlgEquiv hpoly ℚ⟩⟩

end ConcreteWitness

end BrauerConfiguration
