module

public import PaperLib.AlgebraicGeometry.FlagVarieties.ParabolicBruhat
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.Kilmoyer
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.SphericalSubgroup

import PaperLib.GroupTheory.Coxeter.TitsSystem.SplitBNPair
import PaperLib.RepresentationTheory.LinearGroup.ParabolicSemistability
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjectiveLine
import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Double Flag Varieties, Stabilizer Sphericity, and Multiple-Flag Dichotomy

Building on `PaperLib.AlgebraicGeometry.SphericalFlagVariety.Kilmoyer` and
`PaperLib.AlgebraicGeometry.SphericalFlagVariety.SphericalSubgroup`, this module formalizes the
Tits-system and linear-group parts: spherical double flag coset spaces,
representative-independent Weyl parametrizations of parabolic double cosets and diagonal $G$-orbits,
parabolic Schubert cell decompositions of $P_I$-orbits on $G / P_J$, the stabilizer intersection
sphericity criterion, and the multiple-flag sphericity dichotomy between $\mathrm{GL}_2(k)$ and
$\mathrm{GL}_3(k)$.

## Main declarations

- `TauCeti.TitsSystem.IsSphericalDoubleFlag`,
  `TauCeti.TitsSystem.minimalDoubleCosetRepEquivParabolicDoubleCoset`,
  `TauCeti.TitsSystem.minimalDoubleCosetRepEquivDoubleFlagOrbit`,
  `TauCeti.TitsSystem.image_mk_doubleCoset_standardParabolic_eq_iUnion_parabolicSchubertCell`,
  `TauCeti.TitsSystem.pairwise_disjoint_parabolicSchubertCell_doubleCoset`,
  `TauCeti.TitsSystem.isSphericalDoubleFlag_iff_forall_bruhatCell`,
  `TauCeti.TitsSystem.isSphericalDoubleFlag_iff_exists_bruhatCell`,
  `TauCeti.TitsSystem.isSphericalDoubleFlag_univ_left`,
  `TauCeti.TitsSystem.isSphericalDoubleFlag_univ_right`
- `TauCeti.isSphericalDoubleFlag_glTitsSystem_one_empty`,
  `TauCeti.card_borelOrbitQuotient_glTwo_doubleFlag`,
  `TauCeti.card_borelOrbitQuotient_glTwo_standardParabolic_empty`,
  `TauCeti.finite_orbitQuotient_glTwo_tripleFlag`,
  `TauCeti.card_orbitQuotient_glTwo_tripleFlag`,
  `TauCeti.infinite_borelOrbitQuotient_glTwo_tripleFlag`,
  `TauCeti.not_finite_borelOrbitQuotient_glTwo_tripleFlag`,
  `TauCeti.not_isSphericalDoubleFlag_glTitsSystem_two_empty`,
  `TauCeti.glTwo_multipleFlag_rat_witness`,
  `TauCeti.glThree_doubleFlag_rat_witness`
-/

@[expose] public section

open scoped Pointwise

/-! ### Double Flag Orbit Parametrization and Stabilizer Sphericity Criterion -/

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] (T : TitsSystem G)

/-- A double flag coset space $(G / P_I) \times (G / P_J)$ ($I, J \subseteq S$) is **spherical** for
$T = (G, B, N, S)$ if $B$ has finitely many diagonal orbits on $(G / P_I) \times (G / P_J)$. -/
def IsSphericalDoubleFlag (I J : Set T.simple) : Prop :=
  Finite (MulAction.orbitRel.Quotient T.subgroupB
    ((G ⧸ T.standardParabolic I) × (G ⧸ T.standardParabolic J)))

/-- Definitional unfolding of `IsSphericalDoubleFlag`. -/
theorem isSphericalDoubleFlag_def (I J : Set T.simple) :
    T.IsSphericalDoubleFlag I J =
      Finite (MulAction.orbitRel.Quotient T.subgroupB
        ((G ⧸ T.standardParabolic I) × (G ⧸ T.standardParabolic J))) := rfl

/-- A double flag space $(G / P_I) \times (G / P_J)$ is spherical if and only if $B$ has finitely
many diagonal orbits on it. -/
@[simp, grind =]
theorem isSphericalDoubleFlag_iff (I J : Set T.simple) :
    T.IsSphericalDoubleFlag I J ↔
      Finite (MulAction.orbitRel.Quotient T.subgroupB
        ((G ⧸ T.standardParabolic I) × (G ⧸ T.standardParabolic J))) := Iff.rfl

/-- Canonical representative-independent bijection
${}^I W^J \xrightarrow{\sim} P_I \backslash G / P_J$ sending $d \in {}^I W^J$ to $P_I n_d P_J$ for
any Bruhat cell representative $n_d \in B d B$. -/
noncomputable def minimalDoubleCosetRepEquivParabolicDoubleCoset (I J : Set T.simple) :
    {d : T.WeylGroup // T.coxeterSystem.IsMinimalDoubleCosetRep I J d} ≃
      DoubleCoset.Quotient (T.standardParabolic I : Set G) (T.standardParabolic J) :=
  (T.coxeterSystem.minimalDoubleCosetRepEquiv I J).trans
    ((DoubleCoset.quotientCongr (T.coxeterSystem.parabolic I) (T.coxeterSystem.parabolic J)
      (MulEquiv.refl T.WeylGroup) (by simp) (by simp)).trans
      (T.parabolicDoubleCosetEquiv I J))

/-- Definitional unfolding of `minimalDoubleCosetRepEquivParabolicDoubleCoset`. -/
theorem minimalDoubleCosetRepEquivParabolicDoubleCoset_def (I J : Set T.simple) :
    T.minimalDoubleCosetRepEquivParabolicDoubleCoset I J =
      (T.coxeterSystem.minimalDoubleCosetRepEquiv I J).trans
        ((DoubleCoset.quotientCongr (T.coxeterSystem.parabolic I) (T.coxeterSystem.parabolic J)
          (MulEquiv.refl T.WeylGroup) (by simp) (by simp)).trans
          (T.parabolicDoubleCosetEquiv I J)) := rfl

/-- Evaluating `minimalDoubleCosetRepEquivParabolicDoubleCoset` on $d \in {}^I W^J$ gives
$P_I n P_J$ for any $n \in B d B$. -/
theorem minimalDoubleCosetRepEquivParabolicDoubleCoset_apply_of_mem_bruhatCell
    (I J : Set T.simple) (d : {d : T.WeylGroup // T.coxeterSystem.IsMinimalDoubleCosetRep I J d})
    {n : G} (hn : n ∈ T.bruhatCell d.1) :
    T.minimalDoubleCosetRepEquivParabolicDoubleCoset I J d =
      DoubleCoset.mk (T.standardParabolic I) (T.standardParabolic J) n := by
  rw [minimalDoubleCosetRepEquivParabolicDoubleCoset_def, Equiv.trans_apply, Equiv.trans_apply,
    CoxeterSystem.minimalDoubleCosetRepEquiv_apply, DoubleCoset.quotientCongr_apply_mk,
    MulEquiv.refl_apply, T.parabolicDoubleCosetEquiv_apply_mk I J hn]

/-- Inverse evaluation of `minimalDoubleCosetRepEquivParabolicDoubleCoset` on $g \in B w B$. -/
theorem minimalDoubleCosetRepEquivParabolicDoubleCoset_symm_mk_of_mem_bruhatCell
    (I J : Set T.simple) {w : T.WeylGroup} {g : G} (hg : g ∈ T.bruhatCell w) :
    (T.minimalDoubleCosetRepEquivParabolicDoubleCoset I J).symm
        (DoubleCoset.mk (T.standardParabolic I) (T.standardParabolic J) g) =
      ⟨T.coxeterSystem.minimalDoubleCosetRep I J w,
        T.coxeterSystem.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J w⟩ := by
  apply (T.minimalDoubleCosetRepEquivParabolicDoubleCoset I J).injective
  obtain ⟨n, -, hn⟩ := T.exists_mem_bruhatCell (T.coxeterSystem.minimalDoubleCosetRep I J w)
  rw [Equiv.apply_symm_apply,
    T.minimalDoubleCosetRepEquivParabolicDoubleCoset_apply_of_mem_bruhatCell I J _ hn,
    eq_comm, T.doubleCosetMk_standardParabolic_eq_iff I J hg hn,
    ← PaperLib.TitsSystem.coxeterSystem_parabolic T I,
    ← PaperLib.TitsSystem.coxeterSystem_parabolic T J, TauCeti.doubleCosetMk_eq_mk_iff_mem]
  exact T.coxeterSystem.minimalDoubleCosetRep_mem_doubleCoset I J w

/-- Canonical representative-independent bijection
${}^I W^J \xrightarrow{\sim} ((G / P_I) \times (G / P_J)) / G$ between minimal $(I, J)$-double-coset
representatives and diagonal $G$-orbits on $(G / P_I) \times (G / P_J)$. -/
noncomputable def minimalDoubleCosetRepEquivDoubleFlagOrbit (I J : Set T.simple) :
    {d : T.WeylGroup // T.coxeterSystem.IsMinimalDoubleCosetRep I J d} ≃
      MulAction.orbitRel.Quotient G ((G ⧸ T.standardParabolic I) × (G ⧸ T.standardParabolic J)) :=
  (T.minimalDoubleCosetRepEquivParabolicDoubleCoset I J).trans
    (TauCeti.doubleCosetEquivOrbitQuotient (T.standardParabolic I) (T.standardParabolic J))

/-- Definitional unfolding of `minimalDoubleCosetRepEquivDoubleFlagOrbit`. -/
theorem minimalDoubleCosetRepEquivDoubleFlagOrbit_def (I J : Set T.simple) :
    T.minimalDoubleCosetRepEquivDoubleFlagOrbit I J =
      (T.minimalDoubleCosetRepEquivParabolicDoubleCoset I J).trans
        (TauCeti.doubleCosetEquivOrbitQuotient
          (T.standardParabolic I) (T.standardParabolic J)) := rfl

/-- Evaluating `minimalDoubleCosetRepEquivDoubleFlagOrbit` on $d \in {}^I W^J$ gives the diagonal
$G$-orbit of $(1 P_I, n P_J)$ for any $n \in B d B$. -/
theorem minimalDoubleCosetRepEquivDoubleFlagOrbit_apply_of_mem_bruhatCell
    (I J : Set T.simple) (d : {d : T.WeylGroup // T.coxeterSystem.IsMinimalDoubleCosetRep I J d})
    {n : G} (hn : n ∈ T.bruhatCell d.1) :
    T.minimalDoubleCosetRepEquivDoubleFlagOrbit I J d =
      Quotient.mk'' (((1 : G) : G ⧸ T.standardParabolic I),
        ((n : G) : G ⧸ T.standardParabolic J)) := by
  rw [minimalDoubleCosetRepEquivDoubleFlagOrbit_def, Equiv.trans_apply,
    T.minimalDoubleCosetRepEquivParabolicDoubleCoset_apply_of_mem_bruhatCell I J d hn,
    ← DoubleCoset.flagOrbitEquivDoubleCoset_symm_eq, DoubleCoset.flagOrbitEquivDoubleCoset_symm_mk]

/-- Inverse evaluation of `minimalDoubleCosetRepEquivDoubleFlagOrbit` when $g_1^{-1} g_2 \in B w B$.
-/
theorem minimalDoubleCosetRepEquivDoubleFlagOrbit_symm_mk_of_mem_bruhatCell
    (I J : Set T.simple) {g₁ g₂ : G} {w : T.WeylGroup} (hw : g₁⁻¹ * g₂ ∈ T.bruhatCell w) :
    (T.minimalDoubleCosetRepEquivDoubleFlagOrbit I J).symm
        (Quotient.mk'' ((g₁ : G ⧸ T.standardParabolic I),
          (g₂ : G ⧸ T.standardParabolic J))) =
      ⟨T.coxeterSystem.minimalDoubleCosetRep I J w,
        T.coxeterSystem.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J w⟩ := by
  rw [minimalDoubleCosetRepEquivDoubleFlagOrbit_def, Equiv.symm_trans_apply,
    ← DoubleCoset.flagOrbitEquivDoubleCoset_symm_eq, Equiv.symm_symm,
    DoubleCoset.flagOrbitEquivDoubleCoset_mk,
    T.minimalDoubleCosetRepEquivParabolicDoubleCoset_symm_mk_of_mem_bruhatCell I J hw]

/-- Parabolic Schubert cell decomposition of a $P_I$-orbit on $G / P_J$: for any $d \in W$ and
$n \in B d B$, $\pi_J(P_I n P_J) = \bigsqcup_{u \in W^J \cap W_I d W_J} C_u^{P_J}$. -/
theorem image_mk_doubleCoset_standardParabolic_eq_iUnion_parabolicSchubertCell
    (I J : Set T.simple) {d : T.WeylGroup} {n : G} (hn : n ∈ T.bruhatCell d) :
    (QuotientGroup.mk : G → G ⧸ T.standardParabolic J) ''
        DoubleCoset.doubleCoset n (T.standardParabolic I) (T.standardParabolic J) =
      ⋃ u : {u : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J u ∧
          u ∈ DoubleCoset.doubleCoset d (T.coxeterSystem.parabolic I)
            (T.coxeterSystem.parabolic J)},
        T.parabolicSchubertCell J u.1 := by
  ext x; simp only [Set.mem_image, Set.mem_iUnion, Subtype.exists, mem_parabolicSchubertCell_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨v, hv, hgv⟩ := (T.mem_doubleCoset_standardParabolic_iff I J hn).mp hg
    rw [← PaperLib.TitsSystem.coxeterSystem_parabolic T I,
      ← PaperLib.TitsSystem.coxeterSystem_parabolic T J] at hv
    let u := T.coxeterSystem.minimalCosetRep J v
    refine ⟨u, ⟨T.coxeterSystem.isMinimalCosetRep_minimalCosetRep J v, ?_⟩, ?_⟩
    · rw [show u = v * (v⁻¹ * u) from (mul_inv_cancel_left v u).symm]
      exact (PaperLib.DoubleCoset.mem_mul_doubleCoset_iff
        (T.coxeterSystem.inv_mul_minimalCosetRep_mem J v)).mpr hv
    · rw [← mem_parabolicSchubertCell_iff, T.parabolicSchubertCell_minimalCosetRep]
      exact ⟨g, hgv, rfl⟩
  · rintro ⟨u, ⟨-, hu_dc⟩, g, hgu, rfl⟩
    refine ⟨g, (T.mem_doubleCoset_standardParabolic_iff I J hn).mpr ?_, rfl⟩
    rw [← PaperLib.TitsSystem.coxeterSystem_parabolic T I,
      ← PaperLib.TitsSystem.coxeterSystem_parabolic T J]
    exact ⟨u, hu_dc, hgu⟩

/-- The parabolic Schubert cells indexed by $W^J \cap W_I d W_J$ are pairwise disjoint. -/
theorem pairwise_disjoint_parabolicSchubertCell_doubleCoset (I J : Set T.simple)
    (d : T.WeylGroup) :
    Pairwise (Function.onFun Disjoint
      (fun u : {u : T.WeylGroup // T.coxeterSystem.IsMinimalCosetRep J u ∧
          u ∈ DoubleCoset.doubleCoset d (T.coxeterSystem.parabolic I)
            (T.coxeterSystem.parabolic J)} ↦
        T.parabolicSchubertCell J u.1)) :=
  fun u₁ u₂ hne ↦ T.pairwise_disjoint_parabolicSchubertCell J
    (i := ⟨u₁.1, u₁.2.1⟩) (j := ⟨u₂.1, u₂.2.1⟩) fun h ↦ hne (Subtype.ext (Subtype.mk.inj h))

/-- **Stabilizer sphericity criterion (universal Bruhat form)**: $(G / P_I) \times (G / P_J)$ is
spherical if and only if ${}^I W^J$ is finite and for every $d \in {}^I W^J$ and every
$n \in B d B$, $P_I \cap n P_J n^{-1}$ is spherical. -/
theorem isSphericalDoubleFlag_iff_forall_bruhatCell (I J : Set T.simple) :
    T.IsSphericalDoubleFlag I J ↔
      Finite {d : T.WeylGroup // T.coxeterSystem.IsMinimalDoubleCosetRep I J d} ∧
        ∀ d : T.WeylGroup, T.coxeterSystem.IsMinimalDoubleCosetRep I J d →
          ∀ n ∈ T.bruhatCell d,
            T.IsSpherical (T.standardParabolic I ⊓
              (T.standardParabolic J).map (MulAut.conj n).toMonoidHom) := by
  rw [T.isSphericalDoubleFlag_iff, MulAction.finite_orbitQuotient_subgroup_iff,
    ← (T.minimalDoubleCosetRepEquivDoubleFlagOrbit I J).finite_iff]
  refine and_congr_right fun _ ↦ ⟨fun h d _ n _ ↦ ?_, fun h ⟨q₁, q₂⟩ ↦ ?_⟩
  · rw [T.isSpherical_iff_finite_doubleCoset,
      ← DoubleCoset.stabilizer_baseFlagPair (T.standardParabolic I) (T.standardParabolic J) n]
    exact h (((1 : G) : G ⧸ T.standardParabolic I), ((n : G) : G ⧸ T.standardParabolic J))
  · induction q₁ using QuotientGroup.induction_on with | H g₁ =>
    induction q₂ using QuotientGroup.induction_on with | H g₂ =>
    rw [← T.isSpherical_iff_finite_doubleCoset]
    obtain ⟨w, hw, -⟩ := T.existsUnique_mem_bruhatCell (g₁⁻¹ * g₂)
    let d := T.coxeterSystem.minimalDoubleCosetRep I J w
    obtain ⟨n₀, -, hn₀⟩ := T.exists_mem_bruhatCell d
    have hmem_dc : g₁⁻¹ * g₂ ∈
        DoubleCoset.doubleCoset (n₀ : G) (T.standardParabolic I) (T.standardParabolic J) := by
      rw [T.mem_doubleCoset_standardParabolic_iff_of_mem_bruhatCell I J hn₀ hw,
        ← PaperLib.TitsSystem.coxeterSystem_parabolic T I,
        ← PaperLib.TitsSystem.coxeterSystem_parabolic T J,
        ← TauCeti.doubleCosetMk_eq_mk_iff_mem, eq_comm, TauCeti.doubleCosetMk_eq_mk_iff_mem]
      exact T.coxeterSystem.minimalDoubleCosetRep_mem_doubleCoset I J w
    obtain ⟨p₁, hp₁, p₂, hp₂, hp_eq⟩ := DoubleCoset.mem_doubleCoset.mp hmem_dc
    have hsmul : ((g₁ : G ⧸ T.standardParabolic I), (g₂ : G ⧸ T.standardParabolic J)) =
        (g₁ * p₁) • (((1 : G) : G ⧸ T.standardParabolic I),
          ((n₀ : G) : G ⧸ T.standardParabolic J)) := by
      refine Prod.ext ((Prod.smul_fst _ _).trans ?_).symm ((Prod.smul_snd _ _).trans ?_).symm
      · rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
        exact QuotientGroup.mk_mul_of_mem g₁ hp₁
      · rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
        have hg₂ : g₂ = g₁ * (p₁ * (n₀ : G) * p₂) := by rw [← hp_eq, mul_inv_cancel_left]
        exact (by rw [hg₂]; group : (g₁ * p₁ * (n₀ : G))⁻¹ * g₂ = p₂) ▸ hp₂
    rw [hsmul, MulAction.stabilizer_smul_eq_stabilizer_map_conj,
      DoubleCoset.stabilizer_baseFlagPair, T.isSpherical_map_conj_iff]
    exact h d (T.coxeterSystem.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J w) (n₀ : G) hn₀

/-- **Stabilizer sphericity criterion (existential Bruhat form)**: $(G / P_I) \times (G / P_J)$ is
spherical if and only if ${}^I W^J$ is finite and for every $d \in {}^I W^J$ there exists some
$n \in B d B$ such that $P_I \cap n P_J n^{-1}$ is spherical. -/
theorem isSphericalDoubleFlag_iff_exists_bruhatCell (I J : Set T.simple) :
    T.IsSphericalDoubleFlag I J ↔
      Finite {d : T.WeylGroup // T.coxeterSystem.IsMinimalDoubleCosetRep I J d} ∧
        ∀ d : T.WeylGroup, T.coxeterSystem.IsMinimalDoubleCosetRep I J d →
          ∃ n ∈ T.bruhatCell d,
            T.IsSpherical (T.standardParabolic I ⊓
              (T.standardParabolic J).map (MulAut.conj n).toMonoidHom) := by
  rw [T.isSphericalDoubleFlag_iff_forall_bruhatCell]
  refine and_congr_right fun _ ↦ forall₂_congr fun d _ ↦ ⟨fun h ↦ ?_, fun ⟨n₀, hn₀, hsph⟩ n hn ↦ ?_⟩
  · obtain ⟨n, -, hn⟩ := T.exists_mem_bruhatCell d; exact ⟨n, hn, h n hn⟩
  · rw [T.bruhatCell_eq_doubleCoset hn₀] at hn
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hn
    have hconj : T.standardParabolic I ⊓
        (T.standardParabolic J).map (MulAut.conj (b₁ * n₀ * b₂)).toMonoidHom =
        (T.standardParabolic I ⊓
          (T.standardParabolic J).map (MulAut.conj n₀).toMonoidHom).map
          (MulAut.conj b₁).toMonoidHom := by
      have hhom : ∀ u v : G, (MulAut.conj (u * v)).toMonoidHom =
          (MulAut.conj u).toMonoidHom.comp (MulAut.conj v).toMonoidHom :=
        fun u v ↦ MonoidHom.ext fun x ↦ by simp [MulAut.conj_apply, mul_assoc]
      rw [Subgroup.map_inf _ _ _ (MulAut.conj b₁).injective,
        hhom (b₁ * n₀) b₂, hhom b₁ n₀, ← Subgroup.map_map, ← Subgroup.map_map,
        MulEquiv.toMonoidHom_eq_coe (MulAut.conj b₁),
        MulEquiv.toMonoidHom_eq_coe (MulAut.conj b₂),
        Subgroup.mem_normalizer_iff_map_conj_eq.mp
          (Subgroup.le_normalizer (T.subgroupB_le_standardParabolic I hb₁)),
        Subgroup.mem_normalizer_iff_map_conj_eq.mp
          (Subgroup.le_normalizer (T.subgroupB_le_standardParabolic J hb₂))]
    rw [hconj, T.isSpherical_map_conj_iff]; exact hsph

/-- When the Weyl group $W$ is finite, $(G / G) \times (G / P_J)$ ($I = S$) is spherical. -/
theorem isSphericalDoubleFlag_univ_left [Finite T.WeylGroup] (J : Set T.simple) :
    T.IsSphericalDoubleFlag Set.univ J := by
  rw [T.isSphericalDoubleFlag_iff_forall_bruhatCell]
  refine ⟨inferInstance, fun _ _ n _ ↦ ?_⟩
  rw [T.standardParabolic_univ, top_inf_eq]; exact T.isSpherical_map_conj_standardParabolic J n

/-- When the Weyl group $W$ is finite, $(G / P_I) \times (G / G)$ ($J = S$) is spherical. -/
theorem isSphericalDoubleFlag_univ_right [Finite T.WeylGroup] (I : Set T.simple) :
    T.IsSphericalDoubleFlag I Set.univ := by
  rw [T.isSphericalDoubleFlag_iff_forall_bruhatCell]
  refine ⟨inferInstance, fun _ _ n _ ↦ ?_⟩
  rw [T.standardParabolic_univ, MulEquiv.toMonoidHom_eq_coe,
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer (Subgroup.mem_top n)),
    inf_top_eq]
  exact T.isSpherical_standardParabolic I

end TauCeti.TitsSystem

/-! ### Multiple Flag Sphericity Dichotomy in $\mathrm{GL}_2(k)$ and $\mathrm{GL}_3(k)$ -/

namespace TauCeti

private noncomputable def orbitQuotientEquivOfClassRep {H X Y ι : Type*} [Group H] [MulAction H X]
    (e : X ≃ Y) (cls : Y → ι) (rep : ι → Y)
    (hinv : ∀ (h : H) x, cls (e (h • x)) = cls (e x))
    (horb : ∀ y, ∃ h : H, e (h • e.symm (rep (cls y))) = y)
    (hrep : ∀ i, cls (rep i) = i) :
    MulAction.orbitRel.Quotient H X ≃ ι where
  toFun q := Quotient.liftOn' q (fun x ↦ cls (e x)) fun _ _ ⟨h, hh⟩ ↦ hh ▸ hinv h _
  invFun i := Quotient.mk'' (e.symm (rep i))
  left_inv q := Quotient.inductionOn' q fun x ↦ by
    obtain ⟨h, hh⟩ := horb (e x)
    exact Quotient.sound' ⟨h⁻¹, inv_smul_eq_iff.mpr (e.injective hh.symm)⟩
  right_inv i := by change cls (e (e.symm (rep i))) = i; rw [e.apply_symm_apply, hrep]

section GLTwoLineHelpers

variable (k : Type*) [Field k]

private def borelPairClass [DecidableEq k] : OnePoint k × OnePoint k → Fin 5
  | (OnePoint.infty, OnePoint.infty) => 0
  | (OnePoint.infty, OnePoint.some _) => 1
  | (OnePoint.some _, OnePoint.infty) => 2
  | (OnePoint.some z₁, OnePoint.some z₂) => if z₁ = z₂ then 3 else 4

private def borelPairRep : Fin 5 → OnePoint k × OnePoint k
  | 0 => (OnePoint.infty, OnePoint.infty)
  | 1 => (OnePoint.infty, (0 : k))
  | 2 => ((0 : k), OnePoint.infty)
  | 3 => ((0 : k), (0 : k))
  | 4 => ((0 : k), (1 : k))

private lemma borel_diag_ne_zero {b : GL (Fin 2) k} (hb : b ∈ GL2Borel k) :
    (b : Matrix (Fin 2) (Fin 2) k) 0 0 ≠ 0 ∧ (b : Matrix (Fin 2) (Fin 2) k) 1 1 ≠ 0 := by
  have hd := b.det_ne_zero
  rw [Matrix.det_fin_two, GL2Borel.mem_iff.mp hb, mul_zero, sub_zero] at hd
  exact mul_ne_zero_iff.mp hd

private lemma borel_smul_some_eq [DecidableEq k] {b : GL (Fin 2) k}
    (hb : b ∈ GL2Borel k) (z : k) :
    b • (z : OnePoint k) = (((b 0 0 * z + b 0 1) / b 1 1 : k) : OnePoint k) := by
  rw [OnePoint.smul_some_eq_ite]; simp [GL2Borel.mem_iff.mp hb, (borel_diag_ne_zero k hb).2]

private lemma borelPairClass_smul [DecidableEq k] {b : GL (Fin 2) k}
    (hb : b ∈ GL2Borel k) (p : OnePoint k × OnePoint k) :
    borelPairClass k (b • p) = borelPairClass k p := by
  have hinf : b • (OnePoint.infty : OnePoint k) = OnePoint.infty :=
    OnePoint.smul_infty_eq_self_iff.mpr (GL2Borel.mem_iff.mp hb)
  obtain ⟨h00, h11⟩ := borel_diag_ne_zero k hb; rcases p with ⟨x, y⟩
  change borelPairClass k (b • x, b • y) = borelPairClass k (x, y)
  cases x with
  | infty => cases y <;> [rw [hinf]; (rw [hinf, borel_smul_some_eq k hb]; rfl)]
  | coe z₁ =>
    cases y with
    | infty => rw [hinf, borel_smul_some_eq k hb]; rfl
    | coe z₂ =>
      rw [borel_smul_some_eq k hb z₁, borel_smul_some_eq k hb z₂]
      change (if (b 0 0 * z₁ + b 0 1) / b 1 1 = (b 0 0 * z₂ + b 0 1) / b 1 1
        then (3 : Fin 5) else 4) = if z₁ = z₂ then 3 else 4
      simp [div_left_inj₀ h11, mul_right_inj' h00]

private noncomputable def tripleClass (t : Fin 3 → OnePoint k) : Fin 5 := by
  classical
  exact if t 0 = t 1 then (if t 1 = t 2 then 0 else 1)
    else if t 0 = t 2 then 2 else if t 1 = t 2 then 3 else 4

private def tripleRep : Fin 5 → Fin 3 → OnePoint k
  | 0 => ![OnePoint.infty, OnePoint.infty, OnePoint.infty]
  | 1 => ![(0 : k), (0 : k), OnePoint.infty]
  | 2 => ![(0 : k), OnePoint.infty, (0 : k)]
  | 3 => ![OnePoint.infty, (0 : k), (0 : k)]
  | 4 => ![(0 : k), (1 : k), OnePoint.infty]

private lemma tripleClass_smul [DecidableEq k] (g : GL (Fin 2) k) (t : Fin 3 → OnePoint k) :
    tripleClass k (g • t) = tripleClass k t := by
  have hinj : Function.Injective fun x : OnePoint k ↦ g • x := (MulAction.bijective g).1
  classical
  simp only [tripleClass, Pi.smul_apply, hinj.eq_iff]

private lemma exists_gl_smul_tripleRep_eq [DecidableEq k] (t : Fin 3 → OnePoint k) :
    ∃ g : GL (Fin 2) k, g • tripleRep k (tripleClass k t) = t := by
  by_cases h01 : t 0 = t 1
  · by_cases h12 : t 1 = t 2
    · rw [show tripleClass k t = 0 by simp only [tripleClass]; split_ifs <;> tauto]
      obtain ⟨c, hg⟩ := (GL2Borel.quotientEquivOnePoint k).surjective (t 0)
      obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective c
      rw [GL2Borel.quotientEquivOnePoint_mk] at hg
      exact ⟨m, funext fun i ↦ by fin_cases i <;> simp [tripleRep, hg, ← h01, ← h12]⟩
    · rw [show tripleClass k t = 1 by simp only [tripleClass]; split_ifs <;> tauto]
      obtain ⟨g, -, hg0, hginf⟩ := OnePoint.exists_smul_zero_infty_eq (h01.trans_ne h12)
      exact ⟨g, funext fun i ↦ by fin_cases i <;> simp [tripleRep, hg0, hginf, ← h01]⟩
  · by_cases h02 : t 0 = t 2
    · rw [show tripleClass k t = 2 by simp only [tripleClass]; split_ifs <;> tauto]
      obtain ⟨g, -, hg0, hginf⟩ := OnePoint.exists_smul_zero_infty_eq h01
      exact ⟨g, funext fun i ↦ by fin_cases i <;> simp [tripleRep, hg0, hginf, ← h02]⟩
    · by_cases h12 : t 1 = t 2
      · rw [show tripleClass k t = 3 by simp only [tripleClass]; split_ifs <;> tauto]
        obtain ⟨g, -, hg0, hginf⟩ := OnePoint.exists_smul_zero_infty_eq (Ne.symm h01)
        exact ⟨g, funext fun i ↦ by fin_cases i <;> simp [tripleRep, hg0, hginf, ← h12]⟩
      · rw [show tripleClass k t = 4 by simp only [tripleClass]; split_ifs <;> tauto]
        obtain ⟨g, hg0, hg1, hginf⟩ := OnePoint.exists_smul_zero_one_infty_eq h01 h02 h12
        exact ⟨g, funext fun i ↦ by fin_cases i <;> simp [tripleRep, hg0, hg1, hginf]⟩

end GLTwoLineHelpers

section GLMultipleFlags

variable (k : Type*) [Field k] [Nontrivial kˣ]

private noncomputable def glTitsCosetEquivOnePoint [DecidableEq k] :
    (GL (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB) ≃ OnePoint k :=
  (Subgroup.quotientEquivOfEq (glTitsSystem_subgroupB k 1)).trans (GL2Borel.quotientEquivOnePoint k)

private lemma glTitsCosetEquivOnePoint_smul [DecidableEq k] (g : GL (Fin 2) k)
    (q : GL (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB) :
    glTitsCosetEquivOnePoint k (g • q) = g • glTitsCosetEquivOnePoint k q := by
  induction q using QuotientGroup.induction_on with | H x =>
  change GL2Borel.quotientEquivOnePoint k (QuotientGroup.mk (g * x)) =
    g • GL2Borel.quotientEquivOnePoint k (QuotientGroup.mk x)
  rw [GL2Borel.quotientEquivOnePoint_mk, GL2Borel.quotientEquivOnePoint_mk, mul_smul]

private lemma mem_gl2Borel_of_mem_subgroupB {b : GL (Fin 2) k}
    (hb : b ∈ (glTitsSystem k 1).subgroupB) : b ∈ GL2Borel k := by
  rwa [glTitsSystem_subgroupB] at hb

private lemma exists_borel_smul_rep_eq [DecidableEq k] (p : OnePoint k × OnePoint k) :
    ∃ b : GL (Fin 2) k, b ∈ (glTitsSystem k 1).subgroupB ∧
      b • borelPairRep k (borelPairClass k p) = p := by
  have mkB (a d : kˣ) (u : k) : GL2Borel.mk a d u ∈ (glTitsSystem k 1).subgroupB := by
    rw [glTitsSystem_subgroupB]; exact GL2Borel.mk_mem a d u
  have smul0 (a : kˣ) (z : k) :
      GL2Borel.mk a 1 z • ((0 : k) : OnePoint k) = (z : OnePoint k) := by
    rw [borel_smul_some_eq k (GL2Borel.mk_mem a 1 z)]; simp
  have smulInf (a d : kˣ) (u : k) :
      GL2Borel.mk a d u • (OnePoint.infty : OnePoint k) = OnePoint.infty :=
    OnePoint.smul_infty_eq_self_iff.mpr (by simp)
  rcases p with ⟨x, y⟩
  cases x with
  | infty =>
    cases y with
    | infty => exact ⟨1, one_mem _, one_smul _ _⟩
    | coe z => exact ⟨GL2Borel.mk 1 1 z, mkB 1 1 z, Prod.ext (smulInf 1 1 z) (smul0 1 z)⟩
  | coe z₁ =>
    cases y with
    | infty => exact ⟨GL2Borel.mk 1 1 z₁, mkB 1 1 z₁, Prod.ext (smul0 1 z₁) (smulInf 1 1 z₁)⟩
    | coe z₂ =>
      by_cases h : z₁ = z₂
      · subst h
        rw [show borelPairClass k ((z₁ : OnePoint k), (z₁ : OnePoint k)) = 3 by
          change (if z₁ = z₁ then (3 : Fin 5) else 4) = 3; simp]
        exact ⟨GL2Borel.mk 1 1 z₁, mkB 1 1 z₁, Prod.ext (smul0 1 z₁) (smul0 1 z₁)⟩
      · rw [show borelPairClass k ((z₁ : OnePoint k), (z₂ : OnePoint k)) = 4 by
          change (if z₁ = z₂ then (3 : Fin 5) else 4) = 4; simp [h]]
        let u := Units.mk0 (z₂ - z₁) (sub_ne_zero.mpr (Ne.symm h))
        refine ⟨GL2Borel.mk u 1 z₁, mkB u 1 z₁, Prod.ext (smul0 u z₁) ?_⟩
        change GL2Borel.mk u 1 z₁ • ((1 : k) : OnePoint k) = (z₂ : OnePoint k)
        rw [borel_smul_some_eq k (GL2Borel.mk_mem u 1 z₁)]; simp [u]

private noncomputable def glTwoDoubleFlagBorelOrbitEquivFinFive :
    MulAction.orbitRel.Quotient (glTitsSystem k 1).subgroupB
      ((GL (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB) ×
        (GL (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB)) ≃ Fin 5 := by
  classical
  let e := (glTitsCosetEquivOnePoint k).prodCongr (glTitsCosetEquivOnePoint k)
  have he : ∀ (b : (glTitsSystem k 1).subgroupB) x,
      e (b • x) = (Subtype.val b : GL (Fin 2) k) • e x := fun b ⟨x₁, x₂⟩ ↦ by
    let b' : GL (Fin 2) k := b.1
    exact Prod.ext (glTitsCosetEquivOnePoint_smul k b' x₁) (glTitsCosetEquivOnePoint_smul k b' x₂)
  exact orbitQuotientEquivOfClassRep e (borelPairClass k) (borelPairRep k)
    (fun b x ↦ by rw [he, borelPairClass_smul k (mem_gl2Borel_of_mem_subgroupB k b.2)])
    (fun y ↦ by
      obtain ⟨b, hb_mem, hb⟩ := exists_borel_smul_rep_eq k y
      exact ⟨⟨b, hb_mem⟩, by rw [he, e.apply_symm_apply, hb]⟩)
    fun i ↦ by fin_cases i <;> simp [borelPairRep, borelPairClass]

/-- Over any field $k$ with $|k^\times| \ge 2$, the double complete flag space
$(\mathrm{GL}_2(k) / B_2(k)) \times (\mathrm{GL}_2(k) / B_2(k))$ is spherical for
`TauCeti.glTitsSystem k 1`. -/
theorem isSphericalDoubleFlag_glTitsSystem_one_empty :
    (glTitsSystem k 1).IsSphericalDoubleFlag ∅ ∅ := by
  rw [TitsSystem.isSphericalDoubleFlag_iff, TitsSystem.standardParabolic_empty]
  exact (glTwoDoubleFlagBorelOrbitEquivFinFive k).finite_iff.mpr inferInstance

/-- Over any field $k$ with $|k^\times| \ge 2$, the Borel subgroup $B_2(k)$ has exact diagonal orbit
count $|((\mathrm{GL}_2(k) / B_2(k)) \times (\mathrm{GL}_2(k) / B_2(k))) / B_2(k)| = 5$. -/
theorem card_borelOrbitQuotient_glTwo_doubleFlag :
    Nat.card (MulAction.orbitRel.Quotient (glTitsSystem k 1).subgroupB
      ((GL (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB) ×
        (GL (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB))) = 5 := by
  rw [Nat.card_congr (glTwoDoubleFlagBorelOrbitEquivFinFive k), Nat.card_fin]

/-- Standard-parabolic form of `card_borelOrbitQuotient_glTwo_doubleFlag` at $I = J = \emptyset$. -/
theorem card_borelOrbitQuotient_glTwo_standardParabolic_empty :
    Nat.card (MulAction.orbitRel.Quotient (glTitsSystem k 1).subgroupB
      ((GL (Fin 2) k ⧸ (glTitsSystem k 1).standardParabolic ∅) ×
        (GL (Fin 2) k ⧸ (glTitsSystem k 1).standardParabolic ∅))) = 5 := by
  rw [TitsSystem.standardParabolic_empty]; exact card_borelOrbitQuotient_glTwo_doubleFlag k

private noncomputable def glTwoTripleFlagOrbitEquivFinFive :
    MulAction.orbitRel.Quotient (GL (Fin 2) k)
      (Fin 3 → (GL (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB)) ≃ Fin 5 := by
  classical
  let e := Equiv.piCongrRight fun _ : Fin 3 ↦ glTitsCosetEquivOnePoint k
  have he : ∀ (g : GL (Fin 2) k) x, e (g • x) = g • e x :=
    fun g x ↦ funext fun i ↦ glTitsCosetEquivOnePoint_smul k g (x i)
  exact orbitQuotientEquivOfClassRep e (tripleClass k) (tripleRep k)
    (fun g x ↦ by rw [he, tripleClass_smul])
    (fun y ↦ by
      obtain ⟨g, hg⟩ := exists_gl_smul_tripleRep_eq k y
      exact ⟨g, by rw [he, e.apply_symm_apply, hg]⟩)
    fun i ↦ by fin_cases i <;> simp [tripleRep, tripleClass]

/-- Over any field $k$ with $|k^\times| \ge 2$, $\mathrm{GL}_2(k)$ has finitely many diagonal orbits
on the triple complete flag space $(\mathrm{GL}_2(k) / B_2(k))^3$. -/
theorem finite_orbitQuotient_glTwo_tripleFlag :
    Finite (MulAction.orbitRel.Quotient (GL (Fin 2) k)
      (Fin 3 → (GL (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB))) :=
  (glTwoTripleFlagOrbitEquivFinFive k).finite_iff.mpr inferInstance

/-- Over any field $k$ with $|k^\times| \ge 2$, $\mathrm{GL}_2(k)$ has exact diagonal orbit count
$|(\mathrm{GL}_2(k) / B_2(k))^3 / \mathrm{GL}_2(k)| = 5$. -/
theorem card_orbitQuotient_glTwo_tripleFlag :
    Nat.card (MulAction.orbitRel.Quotient (GL (Fin 2) k)
      (Fin 3 → (GL (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB))) = 5 := by
  rw [Nat.card_congr (glTwoTripleFlagOrbitEquivFinFive k), Nat.card_fin]

/-- Over an infinite field $k$ (with $|k^\times| \ge 2$), the Borel subgroup $B_2(k)$ has infinitely
many diagonal orbits on the triple complete flag space $(\mathrm{GL}_2(k) / B_2(k))^3$. -/
theorem infinite_borelOrbitQuotient_glTwo_tripleFlag [Infinite k] :
    Infinite (MulAction.orbitRel.Quotient (glTitsSystem k 1).subgroupB
      (Fin 3 → (GL (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB))) := by
  classical
  let e := Equiv.piCongrRight fun _ : Fin 3 ↦ glTitsCosetEquivOnePoint k
  refine Infinite.of_injective
    (fun t : k ↦ (Quotient.mk'' (e.symm ![(0 : k), (1 : k), (t : k)]) :
      MulAction.orbitRel.Quotient (glTitsSystem k 1).subgroupB _))
    fun t₁ t₂ h ↦ ?_
  obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact' h)
  let b' : GL (Fin 2) k := b.1
  have heq : ∀ i : Fin 3, b' • (![(0 : k), (1 : k), (t₂ : k)] : Fin 3 → OnePoint k) i =
      (![(0 : k), (1 : k), (t₁ : k)] : Fin 3 → OnePoint k) i := fun i ↦ by
    have hi := congrArg (glTitsCosetEquivOnePoint k) (congr_fun hb i)
    rw [Pi.smul_apply, Subgroup.smul_def, glTitsCosetEquivOnePoint_smul] at hi
    simpa only [e, b', Equiv.piCongrRight_symm_apply, Pi.map_apply, Equiv.apply_symm_apply] using hi
  have hinf : b' • (OnePoint.infty : OnePoint k) = OnePoint.infty :=
    OnePoint.smul_infty_eq_self_iff.mpr
      (GL2Borel.mem_iff.mp (mem_gl2Borel_of_mem_subgroupB k b.2))
  have hcenter := mem_center_of_smul_zero_one_infty_eq_self (heq 0) (heq 1) hinf
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range] at hcenter
  obtain ⟨u, hu⟩ := hcenter
  have h2 : b' • ((t₂ : k) : OnePoint k) = (t₁ : k) := heq 2
  rw [← hu, scalar_smul_onePoint_eq_self] at h2
  exact (OnePoint.coe_eq_coe.mp h2).symm

/-- Over an infinite field $k$, the Borel orbit space $(\mathrm{GL}_2(k) / B_2(k))^3 / B_2(k)$ is
not finite. -/
theorem not_finite_borelOrbitQuotient_glTwo_tripleFlag [Infinite k] :
    ¬ Finite (MulAction.orbitRel.Quotient (glTitsSystem k 1).subgroupB
      (Fin 3 → (GL (Fin 2) k ⧸ (glTitsSystem k 1).subgroupB))) := fun hfin ↦
  @not_finite _ (infinite_borelOrbitQuotient_glTwo_tripleFlag k) hfin

/-- Over an infinite field $k$ (with $|k^\times| \ge 2$), the double complete flag space
$(\mathrm{GL}_3(k) / B_3(k)) \times (\mathrm{GL}_3(k) / B_3(k))$ is not spherical for
`TauCeti.glTitsSystem k 2`. -/
theorem not_isSphericalDoubleFlag_glTitsSystem_two_empty [Infinite k] :
    ¬ (glTitsSystem k 2).IsSphericalDoubleFlag ∅ ∅ := by
  intro hsph
  rw [TitsSystem.isSphericalDoubleFlag_iff_forall_bruhatCell] at hsph
  let P : GL (Fin 3) k := permutationGL (k := k) Fin.revPerm
  let nN : (glTitsSystem k 2).subgroupN :=
    ⟨P, by simpa only [glTitsSystem_subgroupN] using permutationGL_mem_normalizer Fin.revPerm⟩
  have hd_min :
      (glTitsSystem k 2).coxeterSystem.IsMinimalDoubleCosetRep ∅ ∅ (QuotientGroup.mk nN) := by
    rw [CoxeterSystem.isMinimalDoubleCosetRep_iff_descents, CoxeterSystem.isMinimalCosetRep_iff]
    exact ⟨fun _ hi ↦ hi.elim, fun _ hj ↦ hj.elim⟩
  have hn_cell : P ∈ (glTitsSystem k 2).bruhatCell (QuotientGroup.mk nN) := by
    change (nN : GL (Fin 3) k) ∈ (glTitsSystem k 2).bruhatCell (QuotientGroup.mk nN)
    rw [TitsSystem.bruhatCell_mk]; exact DoubleCoset.mem_doubleCoset_self _ _ _
  have hstab := hsph.2 (QuotientGroup.mk nN) hd_min P hn_cell
  rw [TitsSystem.standardParabolic_empty, glTitsSystem_subgroupB] at hstab
  have hrev_inv : (Fin.revPerm : Equiv.Perm (Fin 3))⁻¹ = Fin.revPerm := Fin.revPerm_symm
  have hPinv : P⁻¹ = P := by simp [P, ← map_inv, hrev_inv]
  have hinf_eq : upperTriangularGroup (Fin 3) k ⊓
      (upperTriangularGroup (Fin 3) k).map (MulAut.conj P).toMonoidHom = diagonalTorus k 3 := by
    refine le_antisymm ?_ ?_
    · rintro g ⟨hgU, y, hyU, rfl⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hgU ⊢
      refine mem_diagonalTorus_iff.mpr fun i j hij ↦ ?_
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hrev : Fin.revPerm j < Fin.revPerm i := by
          simpa only [Fin.revPerm_apply] using Fin.rev_lt_rev.mpr hlt
        have hentry : ((P * y * P⁻¹ : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) i j =
            (y : Matrix (Fin 3) (Fin 3) k) (Fin.revPerm i) (Fin.revPerm j) := by
          rw [hPinv]
          have h := coe_permutationGL_inv_mul_mul_permutationGL_apply (k := k) Fin.revPerm y i j
          change ((P⁻¹ * y * P : GL (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) i j = _ at h
          rwa [hPinv] at h
        exact hentry.trans (UpperTriangularGroup.mem_iff.mp hyU hrev)
      · exact UpperTriangularGroup.mem_iff.mp hgU hgt
    · intro g hgT
      refine ⟨UpperTriangularGroup.diagonalTorus_le hgT, ?_⟩
      obtain ⟨t, rfl⟩ := mem_diagonalTorus_iff_exists_diagGL.mp hgT
      refine Subgroup.mem_map.mpr ⟨diagGL (t ∘ Fin.revPerm),
        UpperTriangularGroup.diagonalTorus_le (mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩),
        ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, P]
      have hmove := mul_diagGL_of_coe_eq_permMatrix (permutationGL (k := k) Fin.revPerm)
        Fin.revPerm (by rw [permutationGL_coe, hrev_inv]) (t ∘ Fin.revPerm)
      rw [show (t ∘ Fin.revPerm) ∘ (Fin.revPerm : Equiv.Perm (Fin 3)) = t by ext; simp] at hmove
      rw [hmove]; group
  rw [hinf_eq] at hstab
  exact not_isSpherical_glTitsSystem_two_diagonalTorus k hstab

end GLMultipleFlags

section RatDoubleFlagWitnesses

/-- Concrete nontrivial positive witness over $\mathbb{Q}$: the double complete flag space of
$\mathrm{GL}_2(\mathbb{Q})$ is spherical with exact Borel orbit count $5$, while the triple flag
space has $5$ $\mathrm{GL}_2(\mathbb{Q})$-orbits and infinitely many $B_2(\mathbb{Q})$-orbits. -/
theorem glTwo_multipleFlag_rat_witness :
    Nontrivial (GL (Fin 2) ℚ) ∧
      (glTitsSystem ℚ 1).IsSphericalDoubleFlag ∅ ∅ ∧
      Nat.card (MulAction.orbitRel.Quotient (glTitsSystem ℚ 1).subgroupB
        ((GL (Fin 2) ℚ ⧸ (glTitsSystem ℚ 1).subgroupB) ×
          (GL (Fin 2) ℚ ⧸ (glTitsSystem ℚ 1).subgroupB))) = 5 ∧
      Nat.card (MulAction.orbitRel.Quotient (GL (Fin 2) ℚ)
        (Fin 3 → (GL (Fin 2) ℚ ⧸ (glTitsSystem ℚ 1).subgroupB))) = 5 ∧
      Infinite (MulAction.orbitRel.Quotient (glTitsSystem ℚ 1).subgroupB
        (Fin 3 → (GL (Fin 2) ℚ ⧸ (glTitsSystem ℚ 1).subgroupB))) :=
  ⟨PaperLib.nontrivial_gl_fin_succ ℚ 1, isSphericalDoubleFlag_glTitsSystem_one_empty ℚ,
    card_borelOrbitQuotient_glTwo_doubleFlag ℚ, card_orbitQuotient_glTwo_tripleFlag ℚ,
    infinite_borelOrbitQuotient_glTwo_tripleFlag ℚ⟩

/-- Concrete nontrivial negative witness over $\mathbb{Q}$: the double complete flag space of
$\mathrm{GL}_3(\mathbb{Q})$ is not spherical, whereas $(\mathrm{GL}_3(\mathbb{Q}) /
\mathrm{GL}_3(\mathbb{Q})) \times (\mathrm{GL}_3(\mathbb{Q}) / B_3(\mathbb{Q}))$ is spherical. -/
theorem glThree_doubleFlag_rat_witness :
    Nontrivial (GL (Fin 3) ℚ) ∧
      (∃ I J : Set (glTitsSystem ℚ 2).simple, (glTitsSystem ℚ 2).IsSphericalDoubleFlag I J) ∧
      (∃ I J : Set (glTitsSystem ℚ 2).simple, ¬ (glTitsSystem ℚ 2).IsSphericalDoubleFlag I J) := by
  have : Finite (glTitsSystem ℚ 2).WeylGroup :=
    (glTitsSystemWeylGroupMulEquivPerm ℚ 2).toEquiv.finite_iff.mpr inferInstance
  exact ⟨PaperLib.nontrivial_gl_fin_succ ℚ 2,
    ⟨Set.univ, ∅, (glTitsSystem ℚ 2).isSphericalDoubleFlag_univ_left ∅⟩,
    ⟨∅, ∅, not_isSphericalDoubleFlag_glTitsSystem_two_empty ℚ⟩⟩

end RatDoubleFlagWitnesses

end TauCeti
