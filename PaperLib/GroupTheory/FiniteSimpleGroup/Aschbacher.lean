module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Aschbacher.Classes
public import PaperLib.GroupTheory.FiniteSimpleGroup.ExpectedOrder
public import Mathlib.LinearAlgebra.Transvection.Basic
import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
import PaperLib.Meta.Megatheorem
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Aschbacher's Maximal Subgroup Theorem and Witnesses (under standard Lean axioms)

This module re-exports `PaperLib.GroupTheory.FiniteSimpleGroup.Aschbacher.Classes` (the eight
geometric collections $\mathcal{C}_1(G), \dots, \mathcal{C}_8(G)$ and residual class
$\mathcal{S}(G)$) and formalizes Aschbacher's maximal subgroup theorem, its
`@[megatheorem_corollary]` consequences, and unmarked (under standard Lean axioms) base-case
witnesses and a hypothesis-sharpness counterexample on $\mathrm{PSL}_3(\mathbb{F}_2)$.

## Main declarations

- `PaperLib.Aschbacher.maximal_subgroup_classification` (`megatheorem`) and
  `@[megatheorem_corollary]` consequences `PaperLib.Aschbacher.mem_class_or_classS_of_maximal`,
  `PaperLib.Aschbacher.isInClassS_of_maximal_not_geometric`,
  `PaperLib.Aschbacher.isAlmostSimple_of_maximal_not_geometric`,
  `PaperLib.Aschbacher.exists_cfsgIndex_socle_of_maximal_not_geometric`.
- Witnesses (under standard Lean axioms) `PaperLib.Aschbacher.standardCoordLine`,
  `PaperLib.Aschbacher.isInClass_c1Reducible_stabilizer_line`,
  `PaperLib.Aschbacher.isInClass_c2Imprimitive_coordFrame`,
  `PaperLib.Aschbacher.exists_nonscalar_gl_stabilizing_subspace`,
  `PaperLib.Aschbacher.isSimpleParam_linear_three_two_one`,
  `PaperLib.Aschbacher.not_isSimpleParam_linear_two_two_one`,
  `PaperLib.Aschbacher.base_case_maximal_c1_coordLine_linear_three_two_one`,
  `PaperLib.Aschbacher.base_case_maximal_c1_hyperplane_linear_three_two_one`, and
  `PaperLib.Aschbacher.sharpness_counterexample_drop_maximality_linear_three_two_one`.
-/

public section

namespace PaperLib.Aschbacher

open _root_.Aschbacher Matrix

section MegatheoremAndCorollaries

/-- **Aschbacher's Maximal Subgroup Theorem for finite classical groups**: for every valid finite
simple classical group $G_0 \le \mathrm{P\Gamma L}_n(\mathbb{F}_{q^u})$, every almost simple
subgroup $G \le \mathrm{P\Gamma L}_n(\mathbb{F}_{q^u})$ with socle $G_0$ (which automatically
preserves the defining form up to semilinear similitude and excludes graph and triality
automorphisms outside $\mathrm{P\Gamma L}_n(\mathbb{F}_{q^u})$), and every maximal subgroup
$H < G$ with $G_0 \not\le H$, either $H \in \mathcal{C}_i(G)$ for some $i \in \{1, \dots, 8\}$ or
$H \in \mathcal{S}(G)$.

References: M. Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math.
**76** (1984), 469–514; P. Kleidman and M. Liebeck, *The Subgroup Structure of the Finite Classical
Groups*, LMS Lecture Note Series **129**, Cambridge Univ. Press (1990). -/
megatheorem maximal_subgroup_classification (spec : ClassicalSpaceSpec) (p f : ℕ) [Fact p.Prime]
    (hv : spec.IsSimpleParam p f)
    (G H : Subgroup (ProjectiveGammaLinearGroup spec.dim (spec.BaseField p f)))
    (hSoc : spec.classicalSocleSubgroup p f ≤ G)
    (hAS : ((spec.classicalSocleSubgroup p f).subgroupOf G).IsAlmostSimpleSocle)
    (hHG : H ≤ G) (hMax : IsCoatom (H.subgroupOf G))
    (hNoSoc : ¬ spec.classicalSocleSubgroup p f ≤ H) :
    (∃ c : ClassIndex, IsInClass c spec p f G H) ∨ IsInClassS spec p f G H

/-- Direct eliminator for a maximal subgroup $K < G$ of an almost simple classical group
$G \le \mathrm{P\Gamma L}_n(\mathbb{F}_{q^u})$ not containing the classical socle $G_0$. -/
@[megatheorem_corollary] theorem mem_class_or_classS_of_maximal (spec : ClassicalSpaceSpec)
    (p f : ℕ) [Fact p.Prime] (hv : spec.IsSimpleParam p f)
    {G : Subgroup (ProjectiveGammaLinearGroup spec.dim (spec.BaseField p f))}
    (hSoc : spec.classicalSocleSubgroup p f ≤ G)
    (hAS : ((spec.classicalSocleSubgroup p f).subgroupOf G).IsAlmostSimpleSocle)
    {K : Subgroup G} (hMax : IsCoatom K)
    (hNoSoc : ¬ (spec.classicalSocleSubgroup p f).subgroupOf G ≤ K) :
    (∃ c : ClassIndex, IsInClass c spec p f G (K.map G.subtype)) ∨
      IsInClassS spec p f G (K.map G.subtype) := by
  refine maximal_subgroup_classification spec p f hv G (K.map G.subtype) hSoc hAS
    (Subgroup.map_subtype_le K) ?_ fun hle ↦ hNoSoc fun x hx ↦ ?_
  · rwa [show (K.map G.subtype).subgroupOf G = K by
      ext x; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
      exact ⟨fun ⟨y, hyK, heq⟩ ↦ Subtype.ext heq ▸ hyK, fun hx ↦ ⟨x, hx, rfl⟩⟩]
  · obtain ⟨y, hyK, hyEq⟩ := Subgroup.mem_map.mp (hle hx); exact Subtype.ext hyEq ▸ hyK

variable {spec : ClassicalSpaceSpec} {p f : ℕ} [Fact p.Prime]
  {G H : Subgroup (ProjectiveGammaLinearGroup spec.dim (spec.BaseField p f))}
  (hv : spec.IsSimpleParam p f) (hSoc : spec.classicalSocleSubgroup p f ≤ G)
  (hAS : ((spec.classicalSocleSubgroup p f).subgroupOf G).IsAlmostSimpleSocle)
  (hHG : H ≤ G) (hMax : IsCoatom (H.subgroupOf G))
  (hNoSoc : ¬ spec.classicalSocleSubgroup p f ≤ H)
  (hNotGeom : ¬ ∃ c : ClassIndex, IsInClass c spec p f G H)

include hv hSoc hAS hHG hMax hNoSoc hNotGeom

/-- Any maximal subgroup $H < G$ not containing $G_0$ and outside $\bigcup_{i=1}^8
\mathcal{C}_i(G)$ lies in $\mathcal{S}(G)$. -/
@[megatheorem_corollary] theorem isInClassS_of_maximal_not_geometric : IsInClassS spec p f G H :=
  (maximal_subgroup_classification spec p f hv G H hSoc hAS hHG hMax hNoSoc).resolve_left hNotGeom

/-- Any maximal subgroup $H < G$ not containing $G_0$ and outside $\bigcup_{i=1}^8
\mathcal{C}_i(G)$ is an almost simple group. -/
@[megatheorem_corollary] theorem isAlmostSimple_of_maximal_not_geometric :
    Group.IsAlmostSimple H :=
  (isInClassS_of_maximal_not_geometric hv hSoc hAS hHG hMax hNoSoc hNotGeom).2.2.1

/-- Any maximal subgroup $H < G$ not containing $G_0$ and outside $\bigcup_{i=1}^8
\mathcal{C}_i(G)$ has socle isomorphic to a non-cyclic carrier on `TauCeti.CFSGIndex`. -/
@[megatheorem_corollary] theorem exists_cfsgIndex_socle_of_maximal_not_geometric :
    ∃ i : TauCeti.CFSGIndex, ¬ i.IsCyclicFamily ∧ Nonempty (Subgroup.socle H ≃* i.Group) := by
  have : Group.IsNonabelianSimple ↥(Subgroup.socle H) :=
    (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp
      (isAlmostSimple_of_maximal_not_geometric hv hSoc hAS hHG hMax hNoSoc
        hNotGeom)).isNonabelianSimple
  exact TauCeti.exists_cfsgIndex_not_isCyclicFamily_of_isNonabelianSimple ↥(Subgroup.socle H)

end MegatheoremAndCorollaries

section StandardAxiomsWitnesses

/-- The $i$-th standard coordinate line $K e_i \le K^n$. -/
@[expose] def standardCoordLine (n : ℕ) (K : Type*) [Semiring K] (i : Fin n) :
    Submodule K (Fin n → K) :=
  Submodule.span K {Pi.single i (1 : K)}

/-- Under standard Lean axioms, witness for $\mathcal{C}_1(G)$: for $n \ge 2$, the stabilizer of
$K e_0 < K^n$
belongs to $\mathcal{C}_1(G)$ in the linear family. -/
theorem isInClass_c1Reducible_stabilizer_line {n p f : ℕ} [Fact p.Prime] (hn : 2 ≤ n)
    (G : Subgroup (ProjectiveGammaLinearGroup n (GaloisField p f))) :
    IsInClass .c1Reducible (.linear n) p f G
      (G ⊓ projectiveSubspaceStabilizer (standardCoordLine n (GaloisField p f) ⟨0, by omega⟩)) := by
  let K := GaloisField p f; let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  refine ⟨standardCoordLine n K i₀, ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩, rfl⟩
  · have hm : Pi.single i₀ (1 : K) ∈ standardCoordLine n K i₀ :=
      Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hm; simpa [Pi.single_eq_same] using congr_fun hm i₀
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (show Pi.single i₁ (1 : K) ∈ standardCoordLine n K i₀ by rw [htop]; trivial)
    have hne : i₁ ≠ i₀ := fun h ↦ one_ne_zero (congr_arg Fin.val h)
    have h0 := congr_fun hc i₁; simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h0

/-- Under standard Lean axioms, witness for $\mathcal{C}_2(G)$: for $t \ge 2$, the
coordinate-frame stabilizer
permuting the $t$ standard coordinate lines of $\mathbb{F}_{p^f}^t$ belongs to $\mathcal{C}_2(G)$.
-/
theorem isInClass_c2Imprimitive_coordFrame {t p f : ℕ} [Fact p.Prime] (ht : 2 ≤ t)
    (G : Subgroup (ProjectiveGammaLinearGroup t (GaloisField p f))) :
    IsInClass .c2Imprimitive (.linear t) p f G
      (G ⊓ projectiveDecompositionStabilizer (standardCoordLine t (GaloisField p f))) := by
  refine ⟨t, standardCoordLine t (GaloisField p f), ⟨ht, ?_, ?_, ?_, trivial⟩, rfl⟩
  · rw [iSupIndep_def]; intro i; rw [Submodule.disjoint_def]; intro x hxi hxj
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxi
    have hzero : (c • Pi.single i (1 : GaloisField p f)) i = 0 :=
      (iSup₂_le fun j hji ↦ Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr (Pi.single_eq_of_ne (Ne.symm hji) 1)) :
        ⨆ j, ⨆ (_ : j ≠ i), standardCoordLine t (GaloisField p f) j ≤
          LinearMap.ker (LinearMap.proj i)) hxj
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hzero
    simp only [hzero, zero_smul]
  · rw [eq_top_iff]; intro x _
    rw [show x = ∑ i : Fin t, x i • Pi.single i (1 : GaloisField p f) by
      ext j; rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i
      (Submodule.smul_mem _ (x i) (Submodule.subset_span (Set.mem_singleton _)))
  · intro i
    have hne : (Pi.single i (1 : GaloisField p f) : Fin t → GaloisField p f) ≠ 0 := fun h ↦
      one_ne_zero (by simpa only [Pi.single_eq_same, Pi.zero_apply] using congr_fun h i)
    rw [standardCoordLine, finrank_span_singleton hne, one_mul]; exact ⟨Nat.zero_lt_one, rfl⟩

/-- Every proper nonzero subspace $W < K^n$ over a field $K$ is stabilized by a nonscalar
transvection $A \in \mathrm{GL}_n(K)$ with nontrivial image in $\mathrm{P\Gamma L}_n(K)$. -/
theorem exists_nonscalar_gl_stabilizing_subspace {n : ℕ} {K : Type*} [Field K]
    {W : Submodule K (Fin n → K)} (hbotW : W ≠ ⊥) (htopW : W ≠ ⊤) :
    ∃ A : GL (Fin n) K,
      (linearEquivToGL n K).symm A ∈ LinearEquiv.transvections K (Fin n → K) ∧
      linearToProjectiveGamma n K A ∈ projectiveSubspaceStabilizer W ∧
      linearToProjectiveGamma n K A ≠ 1 := by
  obtain ⟨w, hwW, hwne⟩ := (Submodule.ne_bot_iff W).mp hbotW
  obtain ⟨v₀, hv₀W⟩ : ∃ v₀ : Fin n → K, v₀ ∉ W := by
    by_contra! hall; exact htopW (eq_top_iff.mpr fun x _ ↦ hall x)
  obtain ⟨φ, hφv₀, hWker⟩ := Submodule.exists_le_ker_of_notMem hv₀W
  have hφw : φ w = 0 := hWker hwW
  let T := LinearEquiv.transvection hφw
  have hT_apply : ∀ x, T x = x + φ x • w := LinearEquiv.transvection.apply hφw
  have hTsymm_apply : ∀ x, T.symm x = x - φ x • w := fun x ↦ by
    dsimp only [T]
    rw [LinearEquiv.transvection.symm_eq hφw (by simp [hφw]), LinearEquiv.transvection.apply,
      smul_neg, sub_eq_add_neg]
  refine ⟨linearEquivToGL n K T, ?_, ?_, fun h1 ↦ ?_⟩
  · simp [T]
  · rw [mem_projectiveSubspaceStabilizer_iff, linearToProjectiveGamma_apply,
      projectiveGammaMapSubmodule_mk]; ext x
    simp only [mem_gammaLinearMapSubmodule_iff, linearToGammaLinear_smul, linearEquivToGL_mulVec]
    refine ⟨fun ⟨u, hu, hux⟩ ↦ ?_, fun hx ↦ ⟨T.symm x, ?_, T.apply_symm_apply x⟩⟩
    · rw [← hux, hT_apply]; exact W.add_mem hu (W.smul_mem (φ u) hwW)
    · rw [hTsymm_apply]; exact W.sub_mem hx (W.smul_mem (φ x) hwW)
  · obtain ⟨u, hu⟩ :
        linearToGammaLinear n K (linearEquivToGL n K T) ∈ gammaScalarSubgroup n K :=
      (QuotientGroup.eq_one_iff _).mp h1
    have hsc : ∀ x, T x = (u : K) • x := fun x ↦ by
      simpa only [linearToGammaLinear_smul, linearEquivToGL_mulVec, scalarToGammaLinear_smul] using
        congr_arg (· • x) hu.symm
    have hw_eq : w = (u : K) • w := by
      have h := hsc w; rwa [hT_apply, hφw, zero_smul, add_zero] at h
    have hu1 : (u : K) = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (show ((u : K) - 1) • w = 0 by
      rw [sub_smul, one_smul, ← hw_eq, sub_self])).resolve_right hwne)
    have hzero : φ v₀ • w = 0 := by
      have h := hsc v₀; rw [hT_apply, hu1, one_smul] at h
      exact add_eq_left.mp h
    exact (smul_eq_zero.mp hzero).elim hφv₀ hwne

/-- Parameter validity witness: $\mathrm{PSL}_3(\mathbb{F}_2)$ satisfies `IsSimpleParam`. -/
theorem isSimpleParam_linear_three_two_one : (ClassicalSpaceSpec.linear 3).IsSimpleParam 2 1 := by
  rw [ClassicalSpaceSpec.isSimpleParam_linear]; decide

/-- Parameter non-validity witness: $\mathrm{PSL}_2(\mathbb{F}_2)$ fails `IsSimpleParam`. -/
theorem not_isSimpleParam_linear_two_two_one :
    ¬ (ClassicalSpaceSpec.linear 2).IsSimpleParam 2 1 := by
  rw [ClassicalSpaceSpec.isSimpleParam_linear]; decide

section SharpnessLinearThreeTwoOne

private lemma galoisField_two_one_eq_zero_or_one (x : GaloisField 2 1) : x = 0 ∨ x = 1 := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 1)
  have hcard : Fintype.card (GaloisField 2 1) = 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 1 (by decide)]; norm_num
  have huniv : ({0, 1} : Finset (GaloisField 2 1)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hcard])
  have hx : x ∈ ({0, 1} : Finset (GaloisField 2 1)) := by rw [huniv]; exact Finset.mem_univ x
  simpa using hx

private lemma units_galoisField_two_one_eq_one (u : (GaloisField 2 1)ˣ) : u = 1 :=
  (galoisField_two_one_eq_zero_or_one u.val).elim (fun h ↦ (u.ne_zero h).elim) (fun h ↦ Units.ext h)

private lemma ringAut_galoisField_two_one_eq_one (σ : RingAut (GaloisField 2 1)) : σ = 1 := by
  ext x; rcases galoisField_two_one_eq_zero_or_one x with rfl | rfl
  · exact map_zero σ
  · exact map_one σ

private lemma sl3_f2_center_eq_bot :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 3) (GaloisField 2 1)) = ⊥ := by
  rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]
  have hcomm : ∀ (i j : Fin 3) (hij : i ≠ j),
      g.1 * Matrix.transvection i j 1 = Matrix.transvection i j 1 * g.1 := fun i j hij ↦
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hg
      ⟨Matrix.transvection i j 1, Matrix.det_transvection_of_ne i j hij 1⟩).symm
  have hsc : g.1 = Matrix.scalar (Fin 3) (g.1 0 0) := by
    ext r c; rw [Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs with hrc
    · subst hrc; by_cases hr0 : r = 0
      · rw [hr0]
      · have h := congrFun (congrFun (hcomm r 0 hr0) r) 0
        rw [Matrix.mul_transvection_apply_same, Matrix.transvection_mul_apply_same, one_mul,
          one_mul] at h; exact add_left_cancel h
    · have h := congrFun (congrFun (hcomm c r (Ne.symm hrc)) r) r
      rw [Matrix.mul_transvection_apply_same,
        Matrix.transvection_mul_apply_of_ne c r r r hrc 1 g.1, one_mul, add_eq_left] at h; exact h
  have hdet := g.2
  rw [hsc, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hdet
  have hg00 : g.1 0 0 = 1 := (galoisField_two_one_eq_zero_or_one _).elim
    (fun h0 ↦ by rw [h0, zero_pow (by decide)] at hdet; exact (zero_ne_one hdet).elim) id
  exact Subtype.ext (by rw [hsc, hg00, map_one]; rfl)

private noncomputable def gl3F2EquivPGL3F2 :
    GL (Fin 3) (GaloisField 2 1) ≃* ProjectiveGammaLinearGroup 3 (GaloisField 2 1) :=
  MulEquiv.ofBijective (linearToProjectiveGamma 3 (GaloisField 2 1))
    ⟨(MonoidHom.ker_eq_bot_iff _).mp (eq_bot_iff.mpr fun A hA ↦ by
        obtain ⟨u, hu⟩ : linearToGammaLinear 3 (GaloisField 2 1) A ∈
            gammaScalarSubgroup 3 (GaloisField 2 1) :=
          (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp hA)
        rw [units_galoisField_two_one_eq_one u, map_one] at hu
        have hL := congrArg SemidirectProduct.left hu
        exact Subgroup.mem_bot.mpr (by simpa using hL.symm)),
     fun q ↦ by
        obtain ⟨⟨A, σ⟩, rfl⟩ := QuotientGroup.mk_surjective q
        rw [ringAut_galoisField_two_one_eq_one σ]; exact ⟨A, rfl⟩⟩

private lemma classicalSocle_linear_three_two_one_eq_top_and_isAlmostSimpleSocle :
    (ClassicalSpaceSpec.linear 3).classicalSocleSubgroup 2 1 = ⊤ ∧
      (((ClassicalSpaceSpec.linear 3).classicalSocleSubgroup 2 1).subgroupOf ⊤).IsAlmostSimpleSocle
    := by
  let K := GaloisField 2 1
  let eSLGL : Matrix.SpecialLinearGroup (Fin 3) K ≃* GL (Fin 3) K :=
    MulEquiv.ofBijective (Matrix.SpecialLinearGroup.mapGL K)
      ⟨fun A B h ↦ Subtype.ext (congrArg Units.val h), fun A ↦
        ⟨⟨A.val, (galoisField_two_one_eq_zero_or_one A.val.det).elim
          (fun h0 ↦ (not_isUnit_zero (h0 ▸ (Matrix.isUnit_iff_isUnit_det A.val).mp A.isUnit)).elim)
          id⟩, Units.ext rfl⟩⟩
  let φ := eSLGL.trans gl3F2EquivPGL3F2
  have htop : (ClassicalSpaceSpec.linear 3).classicalSocleSubgroup 2 1 = ⊤ :=
    eq_top_iff.mpr fun q _ ↦ let ⟨A, hA⟩ := φ.surjective q
      ⟨Matrix.SpecialLinearGroup.mapGL K A, ⟨A, rfl⟩, hA⟩
  have hcomm : commutator (Matrix.SpecialLinearGroup (Fin 3) K) = ⊤ :=
    Matrix.SpecialLinearGroup.commutator_eq_top_of_three_le_card (by rw [Fintype.card_fin])
  have := Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_commutator_eq_top hcomm
  let eSL : Matrix.SpecialLinearGroup (Fin 3) K ≃*
      Matrix.ProjectiveSpecialLinearGroup (Fin 3) K :=
    QuotientGroup.quotientBot.symm.trans
      (QuotientGroup.quotientMulEquivOfEq sl3_f2_center_eq_bot.symm)
  have hnonabSL : Group.IsNonabelianSimple (Matrix.SpecialLinearGroup (Fin 3) K) :=
    @Group.IsNonabelianSimple.mk _ _ eSL.isSimpleGroup fun hc ↦ by
      have hbot := (commutator_eq_bot_iff _).mpr hc; rw [hcomm] at hbot
      let t : Matrix.SpecialLinearGroup (Fin 3) K :=
        ⟨Matrix.transvection 0 1 1, Matrix.det_transvection_of_ne 0 1 (by decide) 1⟩
      have ht1 : t = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top t)
      have h01 := congrFun (congrFun (congrArg Subtype.val ht1) 0) 1
      simp [t, Matrix.transvection] at h01
  have := Group.IsNonabelianSimple.of_mulEquiv φ
  have hAS_top :
      (⊤ : Subgroup (⊤ : Subgroup (ProjectiveGammaLinearGroup 3 K))).IsAlmostSimpleSocle := by
    have : Group.IsNonabelianSimple ↥(⊤ : Subgroup (ProjectiveGammaLinearGroup 3 K)) :=
      Group.IsNonabelianSimple.of_mulEquiv Subgroup.topEquiv.symm
    exact Subgroup.isAlmostSimpleSocle_top_of_isNonabelianSimple _
  refine ⟨htop, ?_⟩; rw [htop]; simpa only [Subgroup.subgroupOf_self] using hAS_top

private lemma not_isInAschbacherC2_linear_three_two_one_top_bot :
    ¬ IsInAschbacherC2 (.linear 3) 2 1 ⊤ ⊥ := by
  let K := GaloisField 2 1
  rintro ⟨t, decomp, ⟨ht, hind, hsup, hdim, -⟩, hEq⟩
  have ht3 : t = 3 := by
    have hdvd : t ∣ 3 := ⟨Module.finrank K (decomp ⟨0, by omega⟩), by
      have := (hdim ⟨0, by omega⟩).2; change Module.finrank K _ * t = 3 at this; linarith⟩
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with rfl | rfl <;> omega
  subst ht3
  have hfin1 : ∀ i : Fin 3, Module.finrank K (decomp i) = 1 := fun i ↦ by
    have h2 : Module.finrank K (decomp i) * 3 = 3 := (hdim i).2; omega
  choose v hv_mem hv_ne using fun i : Fin 3 ↦ (Submodule.ne_bot_iff (decomp i)).mp fun hbot ↦ by
    have h1 := hfin1 i; rw [hbot, finrank_bot] at h1; omega
  have hspan_i : ∀ i : Fin 3, Submodule.span K {v i} = decomp i := fun i ↦
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hv_mem i)))
      (by rw [finrank_span_singleton (hv_ne i), hfin1 i])
  have hli : LinearIndependent K v := hind.linearIndependent decomp hv_mem hv_ne
  have hspan_top : Submodule.span K (Set.range v) = ⊤ := by
    rw [Submodule.span_range_eq_iSup]; simpa only [hspan_i] using hsup
  let b := Module.Basis.mk hli hspan_top.ge; let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let T : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := b.equiv b σ
  have hT_v : ∀ i, T (v i) = v (σ i) := fun i ↦ by
    rw [← Module.Basis.mk_apply hli hspan_top.ge i, ← Module.Basis.mk_apply hli hspan_top.ge (σ i)]
    exact b.equiv_apply (b' := b) (e := σ) i
  have hmap : ∀ (U : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K)), (∀ i, U (v i) = v (σ i)) → ∀ i,
      gammaLinearMapSubmodule (linearToGammaLinear 3 K (linearEquivToGL 3 K U))
        (decomp i) = decomp (σ i) := fun U hU i ↦ by
    rw [← hspan_i i, ← hspan_i (σ i)]; ext x
    simp only [mem_gammaLinearMapSubmodule_iff, linearToGammaLinear_smul, linearEquivToGL_mulVec,
      Submodule.mem_span_singleton]
    exact ⟨fun ⟨_, ⟨c, rfl⟩, h⟩ ↦ ⟨c, by rw [← h, map_smul, hU i]⟩,
      fun ⟨c, h⟩ ↦ ⟨c • v i, ⟨c, rfl⟩, by rw [← h, map_smul, hU i]⟩⟩
  have hmem : linearToProjectiveGamma 3 K (linearEquivToGL 3 K T) ∈
      projectiveDecompositionStabilizer decomp :=
    ⟨fun i ↦ ⟨σ i, (hmap T hT_v i).symm⟩, fun i ↦ ⟨σ i, by
      rw [show (linearToProjectiveGamma 3 K (linearEquivToGL 3 K T))⁻¹ =
        linearToProjectiveGamma 3 K (linearEquivToGL 3 K T.symm) by rw [← map_inv, ← map_inv]; rfl]
      have hTi : ∀ j, T.symm (v j) = v (σ j) := fun j ↦
        T.symm_apply_eq.mpr (by rw [hT_v, Equiv.swap_apply_self])
      exact (hmap T.symm hTi i).symm⟩⟩
  have hT1 : linearEquivToGL 3 K T = 1 := gl3F2EquivPGL3F2.injective
    ((Subgroup.mem_bot.mp (hEq ▸ ⟨Subgroup.mem_top _, hmem⟩)).trans (map_one _).symm)
  have hTv0 : v 1 = v 0 := by
    have h : T (v 0) = v 0 := by
      simpa [linearEquivToGL_mulVec] using congrArg (·.val.mulVec (v 0)) hT1
    rwa [hT_v 0, Equiv.swap_apply_left] at h
  exact hv_ne 1 (Submodule.disjoint_def.mp (hind.pairwiseDisjoint (by decide : (0 : Fin 3) ≠ 1))
    (v 1) (hTv0 ▸ hv_mem 0) (hv_mem 1))

private lemma not_isInAschbacherC3_linear_three_two_one_top_bot :
    ¬ IsInAschbacherC3 (.linear 3) 2 1 ⊤ ⊥ := by
  let K := GaloisField 2 1
  rintro ⟨r, d, hr, hd, hrd, j, ι, hcompat, hEq⟩
  have hr3 : r = 3 := ((Nat.dvd_prime Nat.prime_three).mp
    ⟨d, by change r * d = 3 at hrd; linarith⟩).resolve_left hr.ne_one
  subst hr3
  have hnotSurj : ¬ Function.Surjective j := fun hsurj ↦ by
    have hL : Nat.card (GaloisField 2 (3 * 1)) = 8 := by
      rw [GaloisField.card 2 (3 * 1) (by decide)]; norm_num
    have hK : Nat.card K = 2 := by rw [GaloisField.card 2 1 (by decide)]; norm_num
    have hle : Nat.card (GaloisField 2 (3 * 1)) ≤ Nat.card K :=
      Nat.card_le_card_of_surjective j hsurj
    omega
  rw [Function.Surjective] at hnotSurj; push Not at hnotSurj
  obtain ⟨a, ha⟩ := hnotSurj; have ha0 : a ≠ 0 := fun h0 ↦ ha 0 (by rw [map_zero, h0])
  let T : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := LinearEquiv.ofLinearMap (ι a) (ι a⁻¹)
    (by change ι a * ι a⁻¹ = 1; rw [← map_mul, mul_inv_cancel₀ ha0, map_one])
    (by change ι a⁻¹ * ι a = 1; rw [← map_mul, inv_mul_cancel₀ ha0, map_one])
  have hmem : linearToProjectiveGamma 3 K (linearEquivToGL 3 K T) ∈
      projectiveExtensionStabilizer ι :=
    ⟨linearToGammaLinear 3 K (linearEquivToGL 3 K T), ⟨1, fun b v ↦ by
      simp only [linearToGammaLinear_smul, linearEquivToGL_mulVec, RingAut.one_apply]
      change (ι a * ι b) v = (ι b * ι a) v; rw [← map_mul, ← map_mul, mul_comm a b]⟩, rfl⟩
  have hT1 : linearEquivToGL 3 K T = 1 := gl3F2EquivPGL3F2.injective
    ((Subgroup.mem_bot.mp (hEq ▸ ⟨Subgroup.mem_top _, hmem⟩)).trans (map_one _).symm)
  have heqEnd : ι a = ι (j 1) := LinearMap.ext fun v ↦
    (by simpa [linearEquivToGL_mulVec] using congrArg (·.val.mulVec v) hT1 : T v = v).trans
      (by simp)
  have : Nontrivial ((Fin 3 → K) →ₗ[K] (Fin 3 → K)) := ⟨⟨LinearMap.id, 0, fun h ↦ by
    have := congr_fun (LinearMap.congr_fun h (Pi.single 0 1)) 0; simp at this⟩⟩
  exact ha 1 (ι.injective heqEnd).symm

private lemma not_isInAschbacherC6_linear_three_two_one_top_bot :
    ¬ IsInAschbacherC6 (.linear 3) 2 1 ⊤ ⊥ := by
  let K := GaloisField 2 1
  rintro ⟨r, m, R, -, -, ⟨-, -, hirr, -⟩, hEq⟩
  have hle : R.map (linearToProjectiveGamma 3 K) ≤ (⊥ : Subgroup _) := by
    rw [hEq, top_inf_eq]; intro x hx
    exact Subgroup.mem_normalizer_iff.mpr fun g ↦
      ⟨fun hg ↦ (R.map _).mul_mem ((R.map _).mul_mem hx hg) ((R.map _).inv_mem hx),
       fun hg ↦ by
         simpa [mul_assoc] using (R.map _).mul_mem
           ((R.map _).mul_mem ((R.map _).inv_mem hx) hg) hx⟩
  have hzero01 : ∀ A ∈ {M : Matrix (Fin 3) (Fin 3) K | ∃ g ∈ R, g.val = M}, A 0 1 = 0 := by
    rintro A ⟨g, hgR, rfl⟩
    have hg1 : g = 1 := gl3F2EquivPGL3F2.injective
      ((Subgroup.mem_bot.mp (hle (Subgroup.mem_map_of_mem _ hgR))).trans (map_one _).symm)
    rw [hg1]; simp
  have hspan01 : ∀ A ∈ Submodule.span K {M : Matrix (Fin 3) (Fin 3) K | ∃ g ∈ R, g.val = M},
      A 0 1 = 0 := fun A hA ↦ Submodule.span_induction hzero01 rfl
        (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hA
  simpa [Matrix.single] using hspan01 (Matrix.single 0 1 1)
    (by rw [(isAbsolutelyIrreducibleMatrixSubgroup_iff R).mp hirr]; trivial)

private lemma not_isInAschbacherC8_linear_three_two_one_top_bot :
    ¬ IsInAschbacherC8 (.linear 3) 2 1 ⊤ ⊥ := by
  rintro ⟨S₈, hS₈, -⟩
  rcases hS₈ with ⟨h4, -⟩ | ⟨-, hodd, -⟩ | ⟨-, σ₀, -, hne1, -⟩
  · omega
  · exact (by decide : ¬ Odd 2) hodd
  · exact hne1 (ringAut_galoisField_two_one_eq_one σ₀)

/-- **Under standard Lean axioms, hypothesis-sharpness counterexample (dropping maximality
`IsCoatom`)**: on
`(.linear 3, 2, 1)` ($\mathrm{PSL}_3(\mathbb{F}_2) = \mathrm{P\Gamma L}_3(\mathbb{F}_2)$), the
pair $(G, H) = (\top, \bot)$ satisfies every remaining hypothesis of
`PaperLib.Aschbacher.maximal_subgroup_classification`, yet $H = \bot$ fails all nine classes
$\mathcal{C}_1, \dots, \mathcal{C}_8, \mathcal{S}$. -/
theorem sharpness_counterexample_drop_maximality_linear_three_two_one :
    let spec := ClassicalSpaceSpec.linear 3
    spec.IsSimpleParam 2 1 ∧ spec.classicalSocleSubgroup 2 1 ≤ ⊤ ∧
      ((spec.classicalSocleSubgroup 2 1).subgroupOf ⊤).IsAlmostSimpleSocle ∧
      (⊥ : Subgroup (ProjectiveGammaLinearGroup 3 (GaloisField 2 1))) ≤ ⊤ ∧
      ¬ spec.classicalSocleSubgroup 2 1 ≤ ⊥ ∧
      ¬ ((∃ c : ClassIndex, IsInClass c spec 2 1 ⊤ ⊥) ∨ IsInClassS spec 2 1 ⊤ ⊥) := by
  obtain ⟨htop, hAS⟩ := classicalSocle_linear_three_two_one_eq_top_and_isAlmostSimpleSocle
  refine ⟨isSimpleParam_linear_three_two_one, le_top, hAS, bot_le, ?_, ?_⟩
  · intro hle; rw [htop] at hle
    have : Nontrivial (ProjectiveGammaLinearGroup 3 (GaloisField 2 1)) := by
      have := hAS.isNonabelianSimple.toNontrivial
      obtain ⟨⟨a, _⟩, ⟨b, _⟩, hab⟩ := exists_pair_ne
        ↥(((ClassicalSpaceSpec.linear 3).classicalSocleSubgroup 2 1).subgroupOf ⊤)
      exact ⟨⟨a.1, b.1, fun h ↦ hab (Subtype.ext (Subtype.ext h))⟩⟩
    exact top_ne_bot (le_bot_iff.mp hle)
  · rintro (⟨c, hc⟩ | hS)
    · cases c with
      | c1Reducible =>
        obtain ⟨W, ⟨hbotW, htopW⟩, hEq⟩ := hc
        obtain ⟨A, -, hStab, hne1⟩ := exists_nonscalar_gl_stabilizing_subspace hbotW htopW
        exact hne1 (Subgroup.mem_bot.mp (hEq ▸ ⟨Subgroup.mem_top _, hStab⟩))
      | c2Imprimitive => exact not_isInAschbacherC2_linear_three_two_one_top_bot hc
      | c3FieldExtension => exact not_isInAschbacherC3_linear_three_two_one_top_bot hc
      | c4TensorProduct =>
        obtain ⟨n₁, n₂, -, hn₁, hn₂, hmul, -⟩ := hc; have : n₁ * n₂ = 3 := hmul; nlinarith
      | c5Subfield =>
        obtain ⟨r, e₀, -, -, -, hr, he₀, hmul, -⟩ := hc
        have : r * e₀ = 1 := hmul; have := hr.two_le; nlinarith
      | c6SymplecticType => exact not_isInAschbacherC6_linear_three_two_one_top_bot hc
      | c7TensorInduced =>
        obtain ⟨t, d, -, -, -, ht, hd, hpow, -⟩ := hc
        have hpow3 : d ^ t = 3 := hpow
        have h4 : 4 ≤ d ^ t := le_trans (by decide : 4 ≤ 2 ^ 2)
          (le_trans (Nat.pow_le_pow_left hd 2) (Nat.pow_le_pow_right (by omega) ht))
        omega
      | c8ClassicalSubform => exact not_isInAschbacherC8_linear_three_two_one_top_bot hc
    · obtain ⟨S, hS_as⟩ := (hS.2.2.1 : Group.IsAlmostSimple
        (⊥ : Subgroup (ProjectiveGammaLinearGroup 3 (GaloisField 2 1)))).exists_isAlmostSimpleSocle
      have := hS_as.isNonabelianSimple.toNontrivial; exact not_subsingleton S inferInstance

private lemma isCoatom_of_prime_index {G : Type*} [Group G] {H : Subgroup G}
    (hp : H.index.Prime) : IsCoatom H := by
  refine ⟨fun htop ↦ hp.ne_one (by rw [htop, Subgroup.index_top]), fun M hHM ↦ ?_⟩
  rcases hp.eq_one_or_self_of_dvd M.index (Subgroup.index_dvd_of_le hHM.le) with h1 | heq
  · exact Subgroup.index_eq_one.mp h1
  · have hrel : H.relIndex M = 1 := Nat.eq_of_mul_eq_mul_right hp.pos
      (by rw [← heq, Subgroup.relIndex_mul_index hHM.le, heq, one_mul])
    exact (hHM.ne (le_antisymm hHM.le (Subgroup.relIndex_eq_one.mp hrel))).elim

private lemma mem_stab_coordLine_zero_iff (A : GL (Fin 3) (GaloisField 2 1)) :
    gl3F2EquivPGL3F2 A ∈ projectiveSubspaceStabilizer (standardCoordLine 3 (GaloisField 2 1) 0) ↔
      A.val.mulVec (Pi.single 0 1) = Pi.single 0 1 := by
  let K := GaloisField 2 1; let e₀ : Fin 3 → K := Pi.single 0 1
  rw [show gl3F2EquivPGL3F2 A = linearToProjectiveGamma 3 K A from rfl,
    mem_projectiveSubspaceStabilizer_iff, linearToProjectiveGamma_apply,
    projectiveGammaMapSubmodule_mk, SetLike.ext_iff]
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · have hA : A.val.mulVec e₀ ∈ standardCoordLine 3 K 0 := (h (A.val.mulVec e₀)).mp
      ⟨e₀, Submodule.subset_span (Set.mem_singleton _), rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hA
    rcases galoisField_two_one_eq_zero_or_one c with rfl | rfl
    · exfalso
      have h1 : A⁻¹.val.mulVec (A.val.mulVec e₀) = e₀ := by
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      rw [← hc, zero_smul, Matrix.mulVec_zero] at h1
      exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [e₀] using congr_fun h1.symm 0)
    · exact hc.symm.trans (one_smul K e₀)
  · simp only [mem_gammaLinearMapSubmodule_iff, linearToGammaLinear_smul, standardCoordLine,
      Submodule.mem_span_singleton]
    exact ⟨fun ⟨_, ⟨c, rfl⟩, hx⟩ ↦ ⟨c, by rw [← hx, Matrix.mulVec_smul, h]⟩,
      fun ⟨c, hx⟩ ↦ ⟨c • e₀, ⟨c, rfl⟩, by rw [Matrix.mulVec_smul, h, hx]⟩⟩

private lemma index_stabilizer_coordLine_zero_eq_seven :
    (projectiveSubspaceStabilizer (standardCoordLine 3 (GaloisField 2 1) 0)).index = 7 := by
  let K := GaloisField 2 1; let e₀ : Fin 3 → K := Pi.single (0 : Fin 3) (1 : K)
  let S := (projectiveSubspaceStabilizer (standardCoordLine 3 K 0)).comap
    gl3F2EquivPGL3F2.toMonoidHom
  let act : GL (Fin 3) K → {v : Fin 3 → K // v ≠ 0} := fun A ↦ ⟨A.val.mulVec e₀, fun h0 ↦ by
    have h1 : A⁻¹.val.mulVec (A.val.mulVec e₀) = e₀ := by
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at h1
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [e₀] using congr_fun h1.symm 0)⟩
  have hdesc : ∀ A B : GL (Fin 3) K, act A = act B ↔ A⁻¹ * B ∈ S := fun A B ↦ by
    rw [Subgroup.mem_comap, gl3F2EquivPGL3F2.coe_toMonoidHom, mem_stab_coordLine_zero_iff,
      Subtype.ext_iff]; dsimp only [act]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← h, Matrix.mulVec_mulVec, Units.inv_mul,
        Matrix.one_mulVec]
    · have := congrArg (A.val.mulVec ·) h
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.mul_inv,
        Matrix.one_mulVec] at this; exact this.symm
  have hsurj : Function.Surjective act := fun ⟨v, hv⟩ ↦ by
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, v i = 1 := by
      by_contra! h
      exact hv (funext fun i ↦ (galoisField_two_one_eq_zero_or_one (v i)).resolve_right (h i))
    match i, hi with
    | 0, hi =>
      let M : Matrix (Fin 3) (Fin 3) K := !![v 0, 0, 0; v 1, 1, 0; v 2, 0, 1]
      have hdet : M.det ≠ 0 := by
        simp [M, Matrix.det_fin_three, hi]
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, Subtype.ext ?_⟩
      ext j; fin_cases j <;> simp [act, M, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    | 1, hi =>
      let M : Matrix (Fin 3) (Fin 3) K := !![v 0, 1, 0; v 1, 0, 0; v 2, 0, 1]
      have hdet : M.det ≠ 0 := by
        simp [M, Matrix.det_fin_three, hi]
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, Subtype.ext ?_⟩
      ext j; fin_cases j <;> simp [act, M, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    | 2, hi =>
      let M : Matrix (Fin 3) (Fin 3) K := !![v 0, 1, 0; v 1, 0, 1; v 2, 0, 0]
      have hdet : M.det ≠ 0 := by
        simp [M, Matrix.det_fin_three, hi]
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, Subtype.ext ?_⟩
      ext j; fin_cases j <;> simp [act, M, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  let eQ : (GL (Fin 3) K ⧸ S) ≃ {v : Fin 3 → K // v ≠ 0} := Equiv.ofBijective
    (Quotient.lift act fun A B h ↦ (hdesc A B).mpr (QuotientGroup.leftRel_apply.mp h))
    ⟨fun q₁ q₂ h ↦ by
        obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective q₂
        exact QuotientGroup.eq.mpr ((hdesc A B).mp h),
      fun v ↦ let ⟨A, hA⟩ := hsurj v; ⟨QuotientGroup.mk A, hA⟩⟩
  have hidx : (projectiveSubspaceStabilizer (standardCoordLine 3 K 0)).index = S.index :=
    (Subgroup.index_comap_of_surjective _ gl3F2EquivPGL3F2.surjective).symm
  rw [hidx, Subgroup.index_eq_card, Nat.card_congr eQ]
  classical
  let _ := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 1 (by decide)]; norm_num
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hcardK, Fintype.card_subtype_eq]; norm_num

private lemma base_case_of_index_seven {W : Submodule (GaloisField 2 1) (Fin 3 → GaloisField 2 1)}
    (hbot : W ≠ ⊥) (htop : W ≠ ⊤) (hidx : (projectiveSubspaceStabilizer W).index = 7) :
    let spec := ClassicalSpaceSpec.linear 3; let H := projectiveSubspaceStabilizer W
    spec.IsSimpleParam 2 1 ∧ spec.classicalSocleSubgroup 2 1 ≤ ⊤ ∧
      ((spec.classicalSocleSubgroup 2 1).subgroupOf ⊤).IsAlmostSimpleSocle ∧
      H ≤ ⊤ ∧ IsCoatom (H.subgroupOf ⊤) ∧ ¬ spec.classicalSocleSubgroup 2 1 ≤ H ∧
      IsInClass .c1Reducible spec 2 1 ⊤ H := by
  obtain ⟨hsoc, hAS⟩ := classicalSocle_linear_three_two_one_eq_top_and_isAlmostSimpleSocle
  have hco : IsCoatom (projectiveSubspaceStabilizer W) := isCoatom_of_prime_index (hidx ▸ by decide)
  have hco_top : IsCoatom ((projectiveSubspaceStabilizer W).subgroupOf ⊤) := by
    refine ⟨fun h1 ↦ hco.1 (eq_top_iff.mpr fun x _ ↦
        Subgroup.mem_subgroupOf.mp (h1 ▸ Subgroup.mem_top
          (⟨x, trivial⟩ : ↥(⊤ : Subgroup _)))), fun M hM ↦ ?_⟩
    have hleM : projectiveSubspaceStabilizer W ≤ M.map (⊤ : Subgroup _).subtype :=
      fun x hx ↦ Subgroup.mem_map.mpr ⟨⟨x, trivial⟩,
        hM.le (show (⟨x, trivial⟩ : ↥(⊤ : Subgroup _)) ∈
          (projectiveSubspaceStabilizer W).subgroupOf ⊤ from hx), rfl⟩
    have hM' : projectiveSubspaceStabilizer W < M.map (⊤ : Subgroup _).subtype :=
      lt_of_le_of_ne hleM fun heq ↦ hM.ne (le_antisymm hM.le fun ⟨x, _⟩ hx ↦ by
        have hx' : x ∈ M.map (⊤ : Subgroup _).subtype :=
          Subgroup.mem_map.mpr ⟨⟨x, trivial⟩, hx, rfl⟩
        rw [← heq] at hx'; exact hx')
    rw [eq_top_iff]; intro ⟨x, _⟩ _
    have htopM : M.map (⊤ : Subgroup _).subtype = ⊤ := hco.2 _ hM'
    obtain ⟨⟨y, _⟩, hyM, hyx⟩ := Subgroup.mem_map.mp (htopM.symm ▸ Subgroup.mem_top x)
    exact (Subtype.ext hyx : (⟨y, trivial⟩ : ↥(⊤ : Subgroup _)) = ⟨x, trivial⟩) ▸ hyM
  refine ⟨isSimpleParam_linear_three_two_one, le_top, hAS, le_top, hco_top,
    fun hle ↦ hco.1 (top_le_iff.mp (hsoc ▸ hle)), ⟨W, ⟨hbot, htop⟩, (top_inf_eq _).symm⟩⟩

/-- **Full-hypothesis base case under standard Lean axioms 1** for
`PaperLib.Aschbacher.maximal_subgroup_classification`:
on $\mathrm{PSL}_3(\mathbb{F}_2) = \mathrm{P\Gamma L}_3(\mathbb{F}_2)$, the stabilizer of the
coordinate line $\mathbb{F}_2 e_0$ has prime index $7$, satisfies every hypothesis of Aschbacher's
theorem, and belongs unconditionally to $\mathcal{C}_1$. -/
theorem base_case_maximal_c1_coordLine_linear_three_two_one :
    let spec := ClassicalSpaceSpec.linear 3
    let H := projectiveSubspaceStabilizer (standardCoordLine 3 (GaloisField 2 1) 0)
    spec.IsSimpleParam 2 1 ∧ spec.classicalSocleSubgroup 2 1 ≤ ⊤ ∧
      ((spec.classicalSocleSubgroup 2 1).subgroupOf ⊤).IsAlmostSimpleSocle ∧
      H ≤ ⊤ ∧ IsCoatom (H.subgroupOf ⊤) ∧ ¬ spec.classicalSocleSubgroup 2 1 ≤ H ∧
      IsInClass .c1Reducible spec 2 1 ⊤ H := by
  let K := GaloisField 2 1
  have hbot : standardCoordLine 3 K 0 ≠ ⊥ := fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (by
    have hm : Pi.single (0 : Fin 3) (1 : K) ∈ standardCoordLine 3 K 0 :=
      Submodule.subset_span (Set.mem_singleton _)
    rw [h, Submodule.mem_bot] at hm; simpa using congr_fun hm 0)
  have htop : standardCoordLine 3 K 0 ≠ ⊤ := fun h ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (show Pi.single (1 : Fin 3) (1 : K) ∈ standardCoordLine 3 K 0 by rw [h]; trivial)
    simpa using congr_fun hc 1
  exact base_case_of_index_seven hbot htop index_stabilizer_coordLine_zero_eq_seven

/-- **Full-hypothesis base case under standard Lean axioms 2** for
`PaperLib.Aschbacher.maximal_subgroup_classification`:
on $\mathrm{PSL}_3(\mathbb{F}_2) = \mathrm{P\Gamma L}_3(\mathbb{F}_2)$, the stabilizer of the
coordinate hyperplane $\{v \in \mathbb{F}_2^3 \mid v_0 = 0\}$ has prime index $7$, satisfies every
hypothesis of Aschbacher's theorem, and belongs unconditionally to $\mathcal{C}_1$. -/
theorem base_case_maximal_c1_hyperplane_linear_three_two_one :
    let spec := ClassicalSpaceSpec.linear 3
    let W := LinearMap.ker (LinearMap.proj (R := GaloisField 2 1)
      (φ := fun _ : Fin 3 ↦ GaloisField 2 1) 0)
    let H := projectiveSubspaceStabilizer W
    spec.IsSimpleParam 2 1 ∧ spec.classicalSocleSubgroup 2 1 ≤ ⊤ ∧
      ((spec.classicalSocleSubgroup 2 1).subgroupOf ⊤).IsAlmostSimpleSocle ∧
      H ≤ ⊤ ∧ IsCoatom (H.subgroupOf ⊤) ∧ ¬ spec.classicalSocleSubgroup 2 1 ≤ H ∧
      IsInClass .c1Reducible spec 2 1 ⊤ H := by
  let K := GaloisField 2 1
  let W := LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) 0)
  have hbot : W ≠ ⊥ := fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (by
    have hm : Pi.single (1 : Fin 3) (1 : K) ∈ W := by simp [W]
    rw [h, Submodule.mem_bot] at hm; simpa using congr_fun hm 1)
  have htop : W ≠ ⊤ := fun h ↦ by
    have hm : Pi.single (0 : Fin 3) (1 : K) ∈ W := by rw [h]; trivial
    simp [W] at hm
  let invT : GL (Fin 3) K ≃* GL (Fin 3) K :=
    { toFun := fun A ↦ ⟨(A⁻¹).valᵀ, A.valᵀ,
        by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
        by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
      invFun := fun A ↦ ⟨(A⁻¹).valᵀ, A.valᵀ,
        by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
        by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
      left_inv := fun _ ↦ Units.ext rfl
      right_inv := fun _ ↦ Units.ext rfl
      map_mul' := fun A B ↦ Units.ext (by simp [Matrix.transpose_mul]) }
  have hcomap : (projectiveSubspaceStabilizer W).comap gl3F2EquivPGL3F2.toMonoidHom =
      ((projectiveSubspaceStabilizer (standardCoordLine 3 K 0)).comap
        gl3F2EquivPGL3F2.toMonoidHom).comap invT.toMonoidHom := by
    ext A
    change gl3F2EquivPGL3F2 A ∈ projectiveSubspaceStabilizer W ↔
      gl3F2EquivPGL3F2 (invT A) ∈ projectiveSubspaceStabilizer (standardCoordLine 3 K 0)
    rw [mem_stab_coordLine_zero_iff,
      show gl3F2EquivPGL3F2 A = linearToProjectiveGamma 3 K A from rfl,
      mem_projectiveSubspaceStabilizer_iff, linearToProjectiveGamma_apply,
      projectiveGammaMapSubmodule_mk, SetLike.ext_iff]
    refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
    · have h0 : ∀ j : Fin 3, j ≠ 0 → A⁻¹.val 0 j = 0 := fun j hj ↦ by
        obtain ⟨u, huW, hu⟩ := (h _).mpr (show A.val.mulVec (A⁻¹.val.mulVec (Pi.single j 1)) ∈ W by
          rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]; simp [W, hj])
        change A.val.mulVec u = A.val.mulVec (A⁻¹.val.mulVec (Pi.single j 1)) at hu
        have hu' : u = A⁻¹.val.mulVec (Pi.single j 1) := by
          have := congrArg (A⁻¹.val.mulVec ·) hu
          rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec,
            Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
        have h0u : u 0 = 0 := huW
        rw [hu', Matrix.mulVec_single_one] at h0u; exact h0u
      have h00 : A⁻¹.val 0 0 = 1 := (galoisField_two_one_eq_zero_or_one _).elim (fun h00 ↦ by
        have hrow : ∀ j : Fin 3, A⁻¹.val 0 j = 0 := fun j ↦ by
          by_cases hj : j = 0 <;> [exact hj ▸ h00; exact h0 j hj]
        have h1 : (A⁻¹.val * A.val) 0 0 = 1 := by simp
        rw [Matrix.mul_apply] at h1
        have hsum : ∑ j : Fin 3, A⁻¹.val 0 j * A.val j 0 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hrow j, zero_mul]
        exact (zero_ne_one (hsum.symm.trans h1)).elim) id
      ext j
      change ((A⁻¹).valᵀ.mulVec (Pi.single (0 : Fin 3) (1 : K))) j =
        (Pi.single (0 : Fin 3) (1 : K) : Fin 3 → K) j
      rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]
      fin_cases j
      · simpa using h00
      · simp [h0]
      · simp [h0]
    · simp only [mem_gammaLinearMapSubmodule_iff, linearToGammaLinear_smul]
      have hrow : ∀ j : Fin 3, A⁻¹.val 0 j = if j = 0 then 1 else 0 := fun j ↦ by
        have hj := congr_fun h j
        change ((A⁻¹).valᵀ.mulVec (Pi.single (0 : Fin 3) (1 : K))) j =
          (Pi.single (0 : Fin 3) (1 : K) : Fin 3 → K) j at hj
        rwa [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply,
          Pi.single_apply] at hj
      have hmul0 : ∀ v : Fin 3 → K, (A⁻¹.val.mulVec v) 0 = v 0 := fun v ↦ by
        simp only [Matrix.mulVec, dotProduct, hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      refine ⟨fun ⟨u, huW, hux⟩ ↦ ?_, fun hxW ↦ ⟨A⁻¹.val.mulVec x, by
        change (A⁻¹.val.mulVec x) 0 = 0; rw [hmul0]; exact hxW, by
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩⟩
      change x 0 = 0; rw [← hmul0 x, ← hux, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      exact huW
  have hidxW : (projectiveSubspaceStabilizer W).index = 7 := by
    calc (projectiveSubspaceStabilizer W).index
      _ = ((projectiveSubspaceStabilizer W).comap gl3F2EquivPGL3F2.toMonoidHom).index :=
          (Subgroup.index_comap_of_surjective _ gl3F2EquivPGL3F2.surjective).symm
      _ = (((projectiveSubspaceStabilizer (standardCoordLine 3 K 0)).comap
            gl3F2EquivPGL3F2.toMonoidHom).comap invT.toMonoidHom).index := by rw [hcomap]
      _ = ((projectiveSubspaceStabilizer (standardCoordLine 3 K 0)).comap
            gl3F2EquivPGL3F2.toMonoidHom).index :=
          Subgroup.index_comap_of_surjective _ invT.surjective
      _ = (projectiveSubspaceStabilizer (standardCoordLine 3 K 0)).index :=
          Subgroup.index_comap_of_surjective _ gl3F2EquivPGL3F2.surjective
      _ = 7 := index_stabilizer_coordLine_zero_eq_seven
  exact base_case_of_index_seven hbot htop hidxW

end SharpnessLinearThreeTwoOne

end StandardAxiomsWitnesses

end PaperLib.Aschbacher
