module

public import PaperLib.GroupTheory.Coxeter.TitsSystem.Chamber
public import PaperLib.GroupTheory.Coxeter.TitsSystem.SplitBNPair
public import TauCeti.GroupTheory.Coxeter.Poincare

import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell

/-!
# Rank-One Index Parameters, Multiplicative Cell Indices, and Poincaré Formulas

Quantitative theory of Bruhat cells, chamber spheres, standard parabolic coset spaces, and Poincaré
polynomial specializations for Tits systems $(G, B, N, S)$, with $\mathrm{GL}_{n+1}(\mathbb{F})$
evaluations and witnesses on $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$ and
$\mathrm{GL}_2(\mathbb{Q})$.

## Main definitions

- `PaperLib.TitsSystem.rankOneParam`: rank-one index parameter $q_s = q(s)$ of $s \in S$.
- `PaperLib.TitsSystem.bruhatCosetSet`: chamber sphere $S_w = \pi(B w B) \subseteq G / B$.
- `PaperLib.TitsSystem.bruhatCosetEquiv`: canonical $B$-orbit bijection
  $B / (B \cap n B n^{-1}) \simeq S_{n(B \cap N)}$.
- `PaperLib.TitsSystem.standardParabolicQuotientEquivSigma`: decomposition
  $P_J / B \simeq \bigsqcup_{u \in W_J} S_u$.
- `PaperLib.TitsSystem.bruhatCosetProdEquiv`: chamber sphere product bijection
  $S_u \times S_v \simeq S_{u v}$ when $\ell(u v) = \ell(u) + \ell(v)$.

## Main results

- `PaperLib.TitsSystem.natCard_bruhatCosetSet`,
  `PaperLib.TitsSystem.index_subgroupB_subgroupOf_standardParabolic_singleton`,
  `PaperLib.TitsSystem.mem_bruhatCosetSet_iff_weylDist`,
  `PaperLib.TitsSystem.bruhatCosetSet_eq_setOf_weylDist`: chamber sphere cardinalities, rank-one
  parabolic index $1 + q_s$, and Weyl-distance characterization.
- `PaperLib.TitsSystem.existsUnique_weylDist_intermediate`,
  `PaperLib.TitsSystem.existsUnique_bruhatCosetSet_intermediate`,
  `PaperLib.TitsSystem.bruhatCellIndex_mul_of_length_eq`,
  `PaperLib.TitsSystem.bruhatCellIndex_wordProd_of_isReduced`,
  `PaperLib.TitsSystem.bruhatCellIndex_inv`,
  `PaperLib.TitsSystem.rankOneParam_eq_of_conj`: unique intermediate chambers, multiplicativity
  of $q(w)$, inversion invariance, and parameter equality on conjugate simple reflections.
- `PaperLib.TitsSystem.finite_quotient_standardParabolic_iff`,
  `PaperLib.TitsSystem.index_subgroupB_subgroupOf_standardParabolic_eq_finsum`,
  `PaperLib.TitsSystem.natCast_index_subgroupB_eq_eval_poincarePolynomial`: parabolic finiteness
  criterion, Bruhat index sum formula, and Poincaré polynomial specialization.
- `PaperLib.glTitsSystem_rankOneParam`, `PaperLib.glTitsSystem_bruhatCellIndex`,
  `PaperLib.glTitsSystem_index_subgroupB_eq_poincare`, `PaperLib.glTitsSystem_zmod3_rankOneParam`,
  `PaperLib.glTitsSystem_zmod3_index_subgroupB`, `PaperLib.exists_nontrivial_rankOneParam_pos`,
  `PaperLib.exists_nontrivial_rankOneParam_eq_zero`: $\mathrm{GL}_{n+1}(\mathbb{F})$ evaluations
  and nontrivial $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$ and $\mathrm{GL}_2(\mathbb{Q})$
  witnesses.

## References

- N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Springer-Verlag, Berlin, 2002
  (ISBN 3-540-42650-7), Ch. IV, §2.
- N. Iwahori, "Generalized Tits system (Bruhat decomposition) on $p$-adic semisimple groups",
  *Algebraic Groups and Discontinuous Subgroups*, Proc. Sympos. Pure Math. 9, Amer. Math. Soc.,
  Providence, RI, 1966 (DOI 10.1090/pspum/009/0215858).
- P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Graduate Texts in
  Mathematics 248, Springer, New York, 2008 (DOI 10.1007/978-0-387-78835-7).
- A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in Mathematics 231,
  Springer, New York, 2005 (ISBN 3-540-44238-3).
-/

public section

open scoped Pointwise

namespace PaperLib.TitsSystem

open TauCeti

section RankOneParam
variable {G : Type*} [Group G]

/-- The **rank-one index parameter** $q_s \coloneqq q(s) = [B : B \cap \dot{s} B \dot{s}^{-1}]$ of
a simple reflection $s \in S$ in a Tits system $(G, B, N, S)$. -/
noncomputable def rankOneParam (T : TitsSystem G) (s : T.simple) : ℕ :=
  bruhatCellIndex T (s : T.WeylGroup)

/-- Definitional unfolding of `PaperLib.TitsSystem.rankOneParam`. -/
lemma rankOneParam_def (T : TitsSystem G) (s : T.simple) :
    rankOneParam T s = bruhatCellIndex T (s : T.WeylGroup) := (rfl)

/-- Evaluation of `PaperLib.TitsSystem.rankOneParam` on a simple reflection represented by
$n \in N$ as $[B : B \cap n B n^{-1}]$. -/
@[simp, grind =]
theorem rankOneParam_mk (T : TitsSystem G) (n : T.subgroupN)
    (hn : (QuotientGroup.mk n : T.WeylGroup) ∈ T.simple) :
    rankOneParam T ⟨QuotientGroup.mk n, hn⟩ =
      (T.subgroupB ⊓ (MulAut.conj (n : G) • T.subgroupB)).relIndex T.subgroupB :=
  bruhatCellIndex_mk T n

/-- If $s \in S$ is represented by $n \in N$, then $q_s = [B : B \cap n B n^{-1}]$. -/
theorem rankOneParam_eq_relIndex {T : TitsSystem G} {s : T.simple} {n : T.subgroupN}
    (hn : (s : T.WeylGroup) = QuotientGroup.mk n) :
    rankOneParam T s =
      (T.subgroupB ⊓ (MulAut.conj (n : G) • T.subgroupB)).relIndex T.subgroupB := by
  rw [rankOneParam_def, hn, bruhatCellIndex_mk]

/-- In a split $(B, N)$-pair with unipotent subgroup $U$, $q_s = [U : U \cap n U n^{-1}]$. -/
theorem IsSplit.rankOneParam_eq_relIndex {T : TitsSystem G} {p : ℕ} {U : Subgroup G}
    (hS : IsSplit T p U) {s : T.simple} {n : T.subgroupN}
    (hn : (s : T.WeylGroup) = QuotientGroup.mk n) :
    rankOneParam T s = (U ⊓ (MulAut.conj (n : G) • U)).relIndex U := by
  rw [rankOneParam_def, hn, hS.bruhatCellIndex_mk]
end RankOneParam

section BruhatCosetSet
variable {G : Type*} [Group G]

/-- The **chamber sphere** $S_w \coloneqq \pi(B w B) \subseteq G / B$ of $w \in W$. -/
noncomputable def bruhatCosetSet (T : TitsSystem G) (w : T.WeylGroup) : Set (G ⧸ T.subgroupB) :=
  QuotientGroup.mk '' T.bruhatCell w

/-- Definitional unfolding of `PaperLib.TitsSystem.bruhatCosetSet`. -/
lemma bruhatCosetSet_def (T : TitsSystem G) (w : T.WeylGroup) :
    bruhatCosetSet T w = QuotientGroup.mk '' T.bruhatCell w := (rfl)

/-- A coset $g B \in G / B$ belongs to the chamber sphere $S_w$ iff $g \in C(w)$. -/
@[simp, grind =]
theorem mk_mem_bruhatCosetSet_iff {T : TitsSystem G} {g : G} {w : T.WeylGroup} :
    (g : G ⧸ T.subgroupB) ∈ bruhatCosetSet T w ↔ g ∈ T.bruhatCell w := by
  rw [bruhatCosetSet_def, Set.mem_image]
  refine ⟨fun ⟨h, hh, hmk⟩ ↦ ?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
  have hmul := Set.mul_mem_mul hh (QuotientGroup.eq.mp hmk)
  rwa [mul_inv_cancel_left, T.bruhatCell_mul_subgroupB] at hmul

/-- A chamber $c \in G / B$ belongs to $S_w$ if and only if $\delta(1 B, c) = w$. -/
theorem mem_bruhatCosetSet_iff_weylDist {T : TitsSystem G} {c : G ⧸ T.subgroupB}
    {w : T.WeylGroup} :
    c ∈ bruhatCosetSet T w ↔ weylDist T ((1 : G) : G ⧸ T.subgroupB) c = w := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  rw [mk_mem_bruhatCosetSet_iff, weylDist_eq_iff_mem_bruhatCell, inv_one, one_mul]

/-- The chamber sphere $S_w$ coincides with $\{c \in G / B \mid \delta(1 B, c) = w\}$. -/
theorem bruhatCosetSet_eq_setOf_weylDist (T : TitsSystem G) (w : T.WeylGroup) :
    bruhatCosetSet T w =
      {c : G ⧸ T.subgroupB | weylDist T ((1 : G) : G ⧸ T.subgroupB) c = w} := by
  ext c; exact mem_bruhatCosetSet_iff_weylDist

/-- The chamber sphere $S_1$ of the identity Weyl element is the singleton $\{1 B\}$. -/
@[simp]
theorem bruhatCosetSet_one (T : TitsSystem G) :
    bruhatCosetSet T 1 = {((1 : G) : G ⧸ T.subgroupB)} := by
  ext c; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  rw [mk_mem_bruhatCosetSet_iff, T.bruhatCell_one, SetLike.mem_coe, Set.mem_singleton_iff,
    QuotientGroup.eq]
  exact ⟨fun hg ↦ by simpa only [mul_one] using inv_mem hg,
    fun hg ↦ by simpa only [mul_one, inv_inv] using inv_mem hg⟩

/-- Every chamber sphere $S_w \subseteq G / B$ is nonempty. -/
theorem bruhatCosetSet_nonempty (T : TitsSystem G) (w : T.WeylGroup) :
    (bruhatCosetSet T w).Nonempty := by
  obtain ⟨n, -, hn⟩ := T.exists_mem_bruhatCell w
  exact ⟨((n : G) : G ⧸ T.subgroupB), mk_mem_bruhatCosetSet_iff.mpr hn⟩

/-- Two chamber spheres $S_u$ and $S_v$ are disjoint iff $u \ne v$. -/
@[simp]
theorem disjoint_bruhatCosetSet_iff {T : TitsSystem G} {u v : T.WeylGroup} :
    Disjoint (bruhatCosetSet T u) (bruhatCosetSet T v) ↔ u ≠ v := by
  refine ⟨fun h heq ↦ ?_, fun hne ↦ Set.disjoint_left.mpr fun c hcu hcv ↦ ?_⟩
  · subst heq; obtain ⟨c, hc⟩ := bruhatCosetSet_nonempty T u; exact Set.disjoint_left.mp h hc hc
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    exact hne (T.eq_of_mem_bruhatCell_of_mem
      (mk_mem_bruhatCosetSet_iff.mp hcu) (mk_mem_bruhatCosetSet_iff.mp hcv))

/-- The chamber spheres $\{S_w\}_{w \in W}$ are pairwise disjoint in $G / B$. -/
theorem pairwise_disjoint_bruhatCosetSet (T : TitsSystem G) :
    Pairwise (Function.onFun Disjoint (bruhatCosetSet T)) :=
  fun _ _ hne ↦ disjoint_bruhatCosetSet_iff.mpr hne

/-- The chamber spheres $\{S_w\}_{w \in W}$ partition $G / B$. -/
theorem iUnion_bruhatCosetSet_eq_univ (T : TitsSystem G) :
    (⋃ w : T.WeylGroup, bruhatCosetSet T w) = Set.univ :=
  Set.eq_univ_of_forall fun c ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨w, hw, -⟩ := T.existsUnique_mem_bruhatCell g
    exact Set.mem_iUnion.mpr ⟨w, mk_mem_bruhatCosetSet_iff.mpr hw⟩

/-- For $n \in N$, $S_{n(B \cap N)}$ is the left $B$-orbit of $n B$ in $G / B$. -/
theorem bruhatCosetSet_mk_eq_orbit (T : TitsSystem G) (n : T.subgroupN) :
    bruhatCosetSet T (QuotientGroup.mk n) =
      MulAction.orbit T.subgroupB ((n : G) : G ⧸ T.subgroupB) := by
  ext c; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  rw [mk_mem_bruhatCosetSet_iff, T.bruhatCell_mk, mem_doubleCoset_iff_mk_mem_orbit]

/-- For $n \in N$, the stabilizer in $B$ of $n B \in G / B$ is $B \cap n B n^{-1}$. -/
theorem stabilizer_subgroupB_mk_eq (T : TitsSystem G) (n : T.subgroupN) :
    MulAction.stabilizer T.subgroupB ((n : G) : G ⧸ T.subgroupB) =
      (T.subgroupB ⊓ (MulAut.conj (n : G) • T.subgroupB)).subgroupOf T.subgroupB := by
  ext b
  rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, MulAction.Quotient.smul_coe, smul_eq_mul,
    QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_inf, TauCeti.mem_conj_smul,
    ← inv_mem_iff (x := ((b : G) * (n : G))⁻¹ * (n : G)),
    (by group : (((b : G) * (n : G))⁻¹ * (n : G))⁻¹ = (n : G)⁻¹ * (b : G) * (n : G))]
  exact ⟨fun hb ↦ ⟨b.2, hb⟩, And.right⟩

/-- Canonical $B$-orbit bijection $B / (B \cap n B n^{-1}) \xrightarrow{\sim} S_{n(B \cap N)}$. -/
noncomputable def bruhatCosetEquiv (T : TitsSystem G) (n : T.subgroupN) :
    (T.subgroupB ⧸ (T.subgroupB ⊓ (MulAut.conj (n : G) • T.subgroupB)).subgroupOf T.subgroupB) ≃
      bruhatCosetSet T (QuotientGroup.mk n) :=
  Equiv.ofBijective
    (fun q ↦ Quotient.liftOn' q
      (fun b : T.subgroupB ↦ ⟨(((b : G) * (n : G)) : G ⧸ T.subgroupB),
        mk_mem_bruhatCosetSet_iff.mpr <| T.bruhatCell_mk n ▸
          DoubleCoset.mem_doubleCoset.mpr ⟨b, b.2, 1, one_mem _, (mul_one _).symm⟩⟩)
      fun b₁ b₂ h ↦ Subtype.ext <| QuotientGroup.eq.mpr <|
        (by group : (n : G)⁻¹ * ((b₁ : G)⁻¹ * (b₂ : G)) * (n : G) =
          ((b₁ : G) * (n : G))⁻¹ * ((b₂ : G) * (n : G))) ▸ (TauCeti.mem_conj_smul _ _ _).mp
            (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)).2)
    ⟨fun q₁ q₂ hq ↦ by
      induction q₁ using QuotientGroup.induction_on with | H b₁ =>
      induction q₂ using QuotientGroup.induction_on with | H b₂ =>
      exact QuotientGroup.eq.mpr <| Subgroup.mem_subgroupOf.mpr <| Subgroup.mem_inf.mpr
        ⟨(b₁⁻¹ * b₂).2, by
        simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using (TauCeti.mem_conj_smul _ _ _).mpr <|
          (by group : ((b₁ : G) * (n : G))⁻¹ * ((b₂ : G) * (n : G)) =
            (n : G)⁻¹ * ((b₁ : G)⁻¹ * (b₂ : G)) * (n : G)) ▸
              QuotientGroup.eq.mp (congrArg Subtype.val hq)⟩,
     fun ⟨c, hc⟩ ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
      obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ :=
        DoubleCoset.mem_doubleCoset.mp (T.bruhatCell_mk n ▸ mk_mem_bruhatCosetSet_iff.mp hc)
      exact ⟨QuotientGroup.mk ⟨b₁, hb₁⟩, Subtype.ext (QuotientGroup.eq.mpr <|
        (by group : b₂ = (b₁ * (n : G))⁻¹ * (b₁ * (n : G) * b₂)) ▸ hb₂)⟩⟩

/-- Evaluation of `PaperLib.TitsSystem.bruhatCosetEquiv T n` on the coset of $b \in B$ yields
$(b n) B \in G / B$. -/
@[simp]
theorem coe_bruhatCosetEquiv_mk (T : TitsSystem G) (n : T.subgroupN) (b : T.subgroupB) :
    (bruhatCosetEquiv T n (QuotientGroup.mk b) : G ⧸ T.subgroupB) =
      (((b : G) * (n : G)) : G ⧸ T.subgroupB) := (rfl)

/-- The natural-number cardinality of $S_w$ equals the Bruhat cell index $q(w)$. -/
theorem natCard_bruhatCosetSet (T : TitsSystem G) (w : T.WeylGroup) :
    Nat.card (bruhatCosetSet T w) = bruhatCellIndex T w := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [← Nat.card_congr (bruhatCosetEquiv T n), bruhatCellIndex_mk]; rfl

/-- The `Set.ncard` cardinality of the chamber sphere $S_w$ equals the Bruhat cell index
$q(w)$. -/
@[simp]
theorem ncard_bruhatCosetSet (T : TitsSystem G) (w : T.WeylGroup) :
    (bruhatCosetSet T w).ncard = bruhatCellIndex T w :=
  (Nat.card_coe_set_eq _).symm.trans (natCard_bruhatCosetSet T w)

/-- Because $S_w$ is nonempty, $S_w$ is finite if and only if $q(w) > 0$. -/
theorem finite_bruhatCosetSet_iff_pos {T : TitsSystem G} {w : T.WeylGroup} :
    (bruhatCosetSet T w).Finite ↔ 0 < bruhatCellIndex T w := by
  have : Nonempty (bruhatCosetSet T w) := (bruhatCosetSet_nonempty T w).coe_sort
  rw [← Set.finite_coe_iff, ← natCard_bruhatCosetSet, Nat.card_pos_iff]
  exact ⟨fun hf ↦ ⟨inferInstance, hf⟩, And.right⟩
end BruhatCosetSet

section ParabolicCosetDecomposition
variable {G : Type*} [Group G]

/-- Canonical decomposition of $P_J / B$ into $\bigsqcup_{u \in W_J} S_u$. -/
noncomputable def standardParabolicQuotientEquivSigma (T : TitsSystem G) (J : Set T.simple) :
    (T.standardParabolic J ⧸ T.subgroupB.subgroupOf (T.standardParabolic J)) ≃
      Σ u : T.coxeterSystem.parabolic J, bruhatCosetSet T (u : T.WeylGroup) := by
  let fwd : (T.standardParabolic J ⧸ T.subgroupB.subgroupOf (T.standardParabolic J)) →
      Σ u : T.coxeterSystem.parabolic J, bruhatCosetSet T (u : T.WeylGroup) := fun q ↦
    let p : T.standardParabolic J := Quotient.out q
    have hw := (Classical.choose_spec (T.existsUnique_mem_bruhatCell (p : G))).1
    ⟨⟨Classical.choose (T.existsUnique_mem_bruhatCell (p : G)),
        (coxeterSystem_parabolic T J).symm ▸
          (T.mem_standardParabolic_iff_of_mem_bruhatCell hw).mp p.2⟩,
      ⟨((p : G) : G ⧸ T.subgroupB), mk_mem_bruhatCosetSet_iff.mpr hw⟩⟩
  refine Equiv.ofBijective fwd ⟨fun q₁ q₂ heq ↦ ?_, fun ⟨u, ⟨c, hc⟩⟩ ↦ ?_⟩
  · have hval := congrArg (fun z : Σ u : T.coxeterSystem.parabolic J,
        bruhatCosetSet T (u : T.WeylGroup) ↦ (z.2 : G ⧸ T.subgroupB)) heq
    have hq : QuotientGroup.mk (Quotient.out q₁) = QuotientGroup.mk (Quotient.out q₂) :=
      QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (QuotientGroup.eq.mp hval))
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hq
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    have hg_cell : g ∈ T.bruhatCell (u : T.WeylGroup) := mk_mem_bruhatCosetSet_iff.mp hc
    let q : T.standardParabolic J ⧸ T.subgroupB.subgroupOf (T.standardParabolic J) :=
      QuotientGroup.mk ⟨g, T.bruhatCell_subset_standardParabolic_of_mem_closure
        (coxeterSystem_parabolic T J ▸ u.2) hg_cell⟩
    have hB : ((Quotient.out q : T.standardParabolic J) : G)⁻¹ * g ∈ T.subgroupB :=
      Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (QuotientGroup.out_eq' q))
    have hm := Set.mul_mem_mul hg_cell (inv_mem hB); rw [T.bruhatCell_mul_subgroupB] at hm
    have hu_eq : (fwd q).1 = u := Subtype.ext <| T.eq_of_mem_bruhatCell_of_mem
      (Classical.choose_spec (T.existsUnique_mem_bruhatCell _)).1
      ((by group : g * (((Quotient.out q : T.standardParabolic J) : G)⁻¹ * g)⁻¹ =
        ((Quotient.out q : T.standardParabolic J) : G)) ▸ hm)
    have hc_eq : ((fwd q).2 : G ⧸ T.subgroupB) = (g : G ⧸ T.subgroupB) := QuotientGroup.eq.mpr hB
    refine ⟨q, ?_⟩; rcases hfq : fwd q with ⟨u₀, c₀⟩
    rw [hfq] at hu_eq hc_eq; subst hu_eq; exact congrArg (Sigma.mk u₀) (Subtype.ext hc_eq)

/-- The second component of `standardParabolicQuotientEquivSigma T J` on the coset of $p \in P_J$
coerces to $p B \in G / B$. -/
@[simp]
theorem coe_snd_standardParabolicQuotientEquivSigma_mk (T : TitsSystem G) (J : Set T.simple)
    (p : T.standardParabolic J) :
    ((standardParabolicQuotientEquivSigma T J (QuotientGroup.mk p)).2 : G ⧸ T.subgroupB) =
      ((p : G) : G ⧸ T.subgroupB) :=
  QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mp
    (QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk p))))

private theorem finite_fiber_of_finite_quotient_standardParabolic (T : TitsSystem G)
    (J : Set T.simple)
    [Finite (T.standardParabolic J ⧸ T.subgroupB.subgroupOf (T.standardParabolic J))]
    (u : T.coxeterSystem.parabolic J) : Finite (bruhatCosetSet T (u : T.WeylGroup)) :=
  have := Finite.of_equiv _ (standardParabolicQuotientEquivSigma T J)
  Finite.of_injective
    (fun x : bruhatCosetSet T (u : T.WeylGroup) ↦
      (⟨u, x⟩ : Σ v : T.coxeterSystem.parabolic J, bruhatCosetSet T (v : T.WeylGroup)))
    fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2

private noncomputable def parabolicSingletonEquivBool (T : TitsSystem G) (s : T.simple) :
    T.coxeterSystem.parabolic ({s} : Set T.simple) ≃ Bool where
  toFun u := by classical exact decide ((u : T.WeylGroup) = (s : T.WeylGroup))
  invFun b := if b then ⟨(s : T.WeylGroup),
    (mem_coxeterSystem_parabolic_singleton_iff T s _).mpr (Or.inr rfl)⟩ else 1
  left_inv u := by
    classical
    rcases (mem_coxeterSystem_parabolic_singleton_iff T s u.1).mp u.2 with hu | hu <;>
      simp [hu, (T.simple_ne_one s.2).symm, Subtype.ext_iff]
  right_inv b := by classical cases b <;> simp [(T.simple_ne_one s.2).symm]

/-- For $s \in S$, $P_{\{s\}} / B$ is finite if and only if $S_s$ is finite. -/
theorem finite_quotient_standardParabolic_singleton_iff_finite_bruhatCosetSet {T : TitsSystem G}
    {s : T.simple} :
    Finite (T.standardParabolic {s} ⧸ T.subgroupB.subgroupOf (T.standardParabolic {s})) ↔
      (bruhatCosetSet T (s : T.WeylGroup)).Finite := by
  refine ⟨fun _ ↦ Set.finite_coe_iff.mp <|
      finite_fiber_of_finite_quotient_standardParabolic T {s}
        ⟨(s : T.WeylGroup), (mem_coxeterSystem_parabolic_singleton_iff T s _).mpr (Or.inr rfl)⟩,
    fun hs ↦ ?_⟩
  rw [(standardParabolicQuotientEquivSigma T {s}).finite_iff]
  have := Finite.of_equiv Bool (parabolicSingletonEquivBool T s).symm
  have : ∀ u : T.coxeterSystem.parabolic ({s} : Set T.simple),
      Finite (bruhatCosetSet T (u : T.WeylGroup)) := fun u ↦ by
    rcases (mem_coxeterSystem_parabolic_singleton_iff T s u.1).mp u.2 with hu | hu
    · rw [hu, bruhatCosetSet_one]; infer_instance
    · rw [hu]; exact Set.finite_coe_iff.mpr hs
  exact Finite.instSigma

/-- For $s \in S$, the rank-one parabolic coset space $P_{\{s\}} / B$ is finite iff $q_s > 0$. -/
theorem finite_quotient_standardParabolic_singleton_iff {T : TitsSystem G} {s : T.simple} :
    Finite (T.standardParabolic {s} ⧸ T.subgroupB.subgroupOf (T.standardParabolic {s})) ↔
      0 < rankOneParam T s :=
  finite_quotient_standardParabolic_singleton_iff_finite_bruhatCosetSet.trans
    finite_bruhatCosetSet_iff_pos

/-- For $s \in S$ represented by $n \in N$, $P_{\{s\}} / B$ is finite iff
$B / (B \cap n B n^{-1})$ is finite. -/
theorem finite_quotient_standardParabolic_singleton_iff_finite_quotient {T : TitsSystem G}
    {s : T.simple} {n : T.subgroupN} (hn : (s : T.WeylGroup) = QuotientGroup.mk n) :
    Finite (T.standardParabolic {s} ⧸ T.subgroupB.subgroupOf (T.standardParabolic {s})) ↔
      Finite (T.subgroupB ⧸
        (T.subgroupB ⊓ (MulAut.conj (n : G) • T.subgroupB)).subgroupOf T.subgroupB) := by
  rw [finite_quotient_standardParabolic_singleton_iff_finite_bruhatCosetSet, hn,
    ← Set.finite_coe_iff, (bruhatCosetEquiv T n).symm.finite_iff]

/-- When $P_{\{s\}} / B$ is finite, $[P_{\{s\}} : B] = 1 + q_s$. -/
theorem index_subgroupB_subgroupOf_standardParabolic_singleton_of_finite (T : TitsSystem G)
    (s : T.simple)
    [Finite (T.standardParabolic {s} ⧸ T.subgroupB.subgroupOf (T.standardParabolic {s}))] :
    (T.subgroupB.subgroupOf (T.standardParabolic {s})).index = 1 + rankOneParam T s := by
  classical
  have := finite_fiber_of_finite_quotient_standardParabolic T {s}
  let eB := parabolicSingletonEquivBool T s
  have : Fintype (T.coxeterSystem.parabolic ({s} : Set T.simple)) := Fintype.ofEquiv Bool eB.symm
  rw [Subgroup.index, Nat.card_congr (standardParabolicQuotientEquivSigma T {s}), Nat.card_sigma]
  simp only [natCard_bruhatCosetSet]
  rw [← eB.symm.sum_comp (fun u ↦ bruhatCellIndex T (u : T.WeylGroup)), Fintype.sum_bool]
  change bruhatCellIndex T (s : T.WeylGroup) + bruhatCellIndex T 1 = 1 + rankOneParam T s
  rw [bruhatCellIndex_one, ← rankOneParam_def, add_comm]

/-- When $q_s > 0$, the rank-one parabolic index satisfies $[P_{\{s\}} : B] = 1 + q_s$. -/
theorem index_subgroupB_subgroupOf_standardParabolic_singleton {T : TitsSystem G} {s : T.simple}
    (hs : 0 < rankOneParam T s) :
    (T.subgroupB.subgroupOf (T.standardParabolic {s})).index = 1 + rankOneParam T s :=
  have := finite_quotient_standardParabolic_singleton_iff.mpr hs
  index_subgroupB_subgroupOf_standardParabolic_singleton_of_finite T s

/-- When $q_s > 0$, the rank-one parabolic subgroup has index $[P_{\{s\}} : B] \ge 2$. -/
theorem two_le_index_subgroupB_subgroupOf_standardParabolic_singleton {T : TitsSystem G}
    {s : T.simple} (hs : 0 < rankOneParam T s) :
    2 ≤ (T.subgroupB.subgroupOf (T.standardParabolic {s})).index := by
  rw [index_subgroupB_subgroupOf_standardParabolic_singleton hs]; omega

/-- When $P_{\{s\}} / B$ is finite, $[P_{\{s\}} : B] \ge 2$. -/
theorem two_le_index_subgroupB_subgroupOf_standardParabolic_singleton_of_finite (T : TitsSystem G)
    (s : T.simple)
    [Finite (T.standardParabolic {s} ⧸ T.subgroupB.subgroupOf (T.standardParabolic {s}))] :
    2 ≤ (T.subgroupB.subgroupOf (T.standardParabolic {s})).index :=
  two_le_index_subgroupB_subgroupOf_standardParabolic_singleton
    (finite_quotient_standardParabolic_singleton_iff.mp inferInstance)
end ParabolicCosetDecomposition

section MultiplicativeIndex
variable {G : Type*} [Group G]

private theorem length_simple_coe (T : TitsSystem G) (s : T.simple) :
    T.coxeterSystem.length (s : T.WeylGroup) = 1 := by
  rw [← T.coxeterSystem_simple s, T.coxeterSystem.length_simple]

private theorem length_add_split_cons {T : TitsSystem G} {u : T.WeylGroup} {s : T.simple}
    {ω : List T.simple} (hω : T.coxeterSystem.IsReduced (s :: ω))
    (huv : T.coxeterSystem.length (u * ((s : T.WeylGroup) * T.coxeterSystem.wordProd ω)) =
      T.coxeterSystem.length u +
        T.coxeterSystem.length ((s : T.WeylGroup) * T.coxeterSystem.wordProd ω)) :
    let cs := T.coxeterSystem; let v' := cs.wordProd ω
    cs.IsReduced ω ∧ cs.length u ≤ cs.length (u * s) ∧
      cs.length (u * s) = cs.length u + cs.length (s : T.WeylGroup) ∧
      cs.length (u * s * v') = cs.length (u * s) + cs.length v' ∧
      cs.length ((s : T.WeylGroup) * v') = cs.length (s : T.WeylGroup) + cs.length v' := by
  have hω' : T.coxeterSystem.IsReduced ω := by simpa using hω.drop 1
  have h1 := hω.eq; rw [T.coxeterSystem.wordProd_cons, T.coxeterSystem_simple, List.length_cons,
    ← hω'.eq] at h1
  have hle1 := T.coxeterSystem.length_mul_le (u * (s : T.WeylGroup)) (T.coxeterSystem.wordProd ω)
  have hle2 := T.coxeterSystem.length_mul_le u (s : T.WeylGroup)
  rw [length_simple_coe T s] at hle2; rw [mul_assoc] at hle1
  exact ⟨hω', by omega, by rw [length_simple_coe T s]; omega, by rw [mul_assoc]; omega,
    by rw [length_simple_coe T s]; omega⟩

private theorem inv_mul_mem_subgroupB_of_simple_step {T : TitsSystem G} {u : T.WeylGroup}
    {s : T.simple} (hus : T.coxeterSystem.length u ≤ T.coxeterSystem.length (u * (s : T.WeylGroup)))
    {z x₁ x₂ : G} (hx₁ : x₁ ∈ T.bruhatCell u) (hx₂ : x₂ ∈ T.bruhatCell u)
    (hy₁ : x₁⁻¹ * z ∈ T.bruhatCell (s : T.WeylGroup))
    (hy₂ : x₂⁻¹ * z ∈ T.bruhatCell (s : T.WeylGroup)) : x₁⁻¹ * x₂ ∈ T.subgroupB := by
  have hy₂_inv : (x₂⁻¹ * z)⁻¹ ∈ T.bruhatCell (s : T.WeylGroup) := by
    simpa only [T.inv_bruhatCell, T.inv_simple s.2] using Set.inv_mem_inv.mpr hy₂
  have hprod : x₁⁻¹ * x₂ ∈ T.bruhatCell 1 ∪ T.bruhatCell (s : T.WeylGroup) := by
    rw [← T.bruhatCell_mul_self_eq_union_of_mem_simple s.2]
    exact (by group : (x₁⁻¹ * z) * (x₂⁻¹ * z)⁻¹ = x₁⁻¹ * x₂) ▸ Set.mul_mem_mul hy₁ hy₂_inv
  rcases hprod with h1 | hs
  · rwa [T.bruhatCell_one] at h1
  · exfalso
    have hcell_us := T.bruhatCell_mul_eq_of_wordLength_le_right u s.2
      (by rwa [← T.coxeterSystem_length, ← T.coxeterSystem_length])
    have hx₂_us : x₂ ∈ T.bruhatCell (u * (s : T.WeylGroup)) :=
      hcell_us ▸ (mul_inv_cancel_left x₁ x₂) ▸ Set.mul_mem_mul hx₁ hs
    exact T.simple_ne_one s.2 <| mul_left_cancel <|
      (T.eq_of_mem_bruhatCell_of_mem hx₂ hx₂_us).symm.trans (mul_one u).symm

private theorem inv_mul_mem_subgroupB_of_reduced_word {T : TitsSystem G} (z : G) :
    ∀ (ω : List T.simple), T.coxeterSystem.IsReduced ω → ∀ {u : T.WeylGroup},
      T.coxeterSystem.length (u * T.coxeterSystem.wordProd ω) =
        T.coxeterSystem.length u + T.coxeterSystem.length (T.coxeterSystem.wordProd ω) →
      ∀ {x₁ x₂ : G}, x₁ ∈ T.bruhatCell u → x₂ ∈ T.bruhatCell u →
        x₁⁻¹ * z ∈ T.bruhatCell (T.coxeterSystem.wordProd ω) →
        x₂⁻¹ * z ∈ T.bruhatCell (T.coxeterSystem.wordProd ω) → x₁⁻¹ * x₂ ∈ T.subgroupB
  | [], _, _, _, x₁, x₂, _, _, hy₁, hy₂ => by
    rw [CoxeterSystem.wordProd_nil, T.bruhatCell_one] at hy₁ hy₂
    exact (by group : (x₁⁻¹ * z) * (x₂⁻¹ * z)⁻¹ = x₁⁻¹ * x₂) ▸ mul_mem hy₁ (inv_mem hy₂)
  | s :: ω, hω, u, huv, x₁, x₂, hx₁, hx₂, hy₁, hy₂ => by
    rw [T.coxeterSystem.wordProd_cons, T.coxeterSystem_simple] at huv hy₁ hy₂
    obtain ⟨hω', hus, hus_eq, hus_v, hsv_add⟩ := length_add_split_cons hω huv
    rw [← bruhatCell_mul_bruhatCell_of_length_eq T hsv_add] at hy₁ hy₂
    obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := Set.mem_mul.mp hy₁
    obtain ⟨a₂, ha₂, b₂, hb₂, hab₂⟩ := Set.mem_mul.mp hy₂
    have hw₁₂ := inv_mul_mem_subgroupB_of_reduced_word z ω hω' hus_v
      (bruhatCell_mul_bruhatCell_of_length_eq T hus_eq ▸ Set.mul_mem_mul hx₁ ha₁)
      (bruhatCell_mul_bruhatCell_of_length_eq T hus_eq ▸ Set.mul_mem_mul hx₂ ha₂)
      (((by group : (x₁ * a₁)⁻¹ * z = a₁⁻¹ * (x₁⁻¹ * z)).trans
        (hab₁ ▸ inv_mul_cancel_left a₁ b₁)).symm ▸ hb₁)
      (((by group : (x₂ * a₂)⁻¹ * z = a₂⁻¹ * (x₂⁻¹ * z)).trans
        (hab₂ ▸ inv_mul_cancel_left a₂ b₂)).symm ▸ hb₂)
    have hm := Set.mul_mem_mul ha₂ (inv_mem hw₁₂); rw [T.bruhatCell_mul_subgroupB] at hm
    exact inv_mul_mem_subgroupB_of_simple_step hus hx₁ hx₂
      (by simpa only [inv_mul_cancel_left] using ha₁)
      ((by group : a₂ * ((x₁ * a₁)⁻¹ * (x₂ * a₂))⁻¹ = x₂⁻¹ * (x₁ * a₁)) ▸ hm)

/-- **Unique intermediate chamber factorization**: if $\ell(u v) = \ell(u) + \ell(v)$ and
$z \in B (u v) B$, there exists a unique chamber $d \in S_u$ such that $x^{-1} z \in B v B$ for
every coset representative $x \in G$ of $d$. -/
theorem existsUnique_bruhatCosetSet_intermediate {T : TitsSystem G} {u v : T.WeylGroup}
    (huv : T.coxeterSystem.length (u * v) = T.coxeterSystem.length u + T.coxeterSystem.length v)
    {z : G} (hz : z ∈ T.bruhatCell (u * v)) :
    ∃! d : G ⧸ T.subgroupB,
      d ∈ bruhatCosetSet T u ∧ ∀ x : G, (x : G ⧸ T.subgroupB) = d → x⁻¹ * z ∈ T.bruhatCell v := by
  rw [← bruhatCell_mul_bruhatCell_of_length_eq T huv] at hz
  obtain ⟨x₀, hx₀, y₀, hy₀, rfl⟩ := Set.mem_mul.mp hz
  refine ⟨(x₀ : G ⧸ T.subgroupB), ⟨mk_mem_bruhatCosetSet_iff.mpr hx₀, fun x hx ↦ ?_⟩, ?_⟩
  · have hm := Set.mul_mem_mul (QuotientGroup.eq.mp hx) hy₀
    rw [T.subgroupB_mul_bruhatCell] at hm
    exact (by group : (x⁻¹ * x₀) * y₀ = x⁻¹ * (x₀ * y₀)) ▸ hm
  · rintro d ⟨hd_mem, hd_rel⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective d
    obtain ⟨ω, hω, rfl⟩ := T.coxeterSystem.exists_isReduced v
    exact (QuotientGroup.eq.mpr <| inv_mul_mem_subgroupB_of_reduced_word (x₀ * y₀) ω hω huv hx₀
      (mk_mem_bruhatCosetSet_iff.mp hd_mem) (by rwa [inv_mul_cancel_left]) (hd_rel x rfl)).symm

/-- **Unique intermediate chamber for Weyl distance**: if $\ell(u v) = \ell(u) + \ell(v)$ and
$c, e \in G / B$ satisfy $\delta(c, e) = u v$, there exists a unique chamber $d \in G / B$ such
that $\delta(c, d) = u$ and $\delta(d, e) = v$. -/
theorem existsUnique_weylDist_intermediate {T : TitsSystem G} {u v : T.WeylGroup}
    (huv : T.coxeterSystem.length (u * v) = T.coxeterSystem.length u + T.coxeterSystem.length v)
    {c e : G ⧸ T.subgroupB} (hce : weylDist T c e = u * v) :
    ∃! d : G ⧸ T.subgroupB, weylDist T c d = u ∧ weylDist T d e = v := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective e
  have hgz : g⁻¹ * z ∈ T.bruhatCell (u * v) := (weylDist_eq_iff_mem_bruhatCell T).mp hce
  obtain ⟨d₀, ⟨hd₀_u, hd₀_v⟩, huniq⟩ := existsUnique_bruhatCosetSet_intermediate huv hgz
  obtain ⟨x₀, hx₀_eq⟩ := QuotientGroup.mk_surjective d₀
  refine ⟨g • d₀, ⟨?_, ?_⟩, fun d ⟨hcd, hde⟩ ↦ ?_⟩
  · rw [← weylDist_smul T g⁻¹]
    simpa only [MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel, inv_smul_smul]
      using mem_bruhatCosetSet_iff_weylDist.mp hd₀_u
  · rw [← hx₀_eq, MulAction.Quotient.smul_coe, smul_eq_mul, weylDist_eq_iff_mem_bruhatCell T]
    exact (by group : x₀⁻¹ * (g⁻¹ * z) = (g * x₀)⁻¹ * z) ▸ hd₀_v x₀ hx₀_eq
  · have hd' : g⁻¹ • d = d₀ := huniq (g⁻¹ • d) ⟨by
        rw [mem_bruhatCosetSet_iff_weylDist, ← weylDist_smul T g]
        simpa only [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, smul_inv_smul] using hcd,
      fun x hx ↦ by
        have hgd : ((g * x) : G ⧸ T.subgroupB) = d := by
          rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, hx, smul_inv_smul]
        rw [← hgd, weylDist_eq_iff_mem_bruhatCell T] at hde
        exact (by group : (g * x)⁻¹ * z = x⁻¹ * (g⁻¹ * z)) ▸ hde⟩
    simpa only [smul_inv_smul] using congrArg (g • ·) hd'

/-- **Unique intermediate chamber from the base chamber $1 B$**: if $\ell(u v) = \ell(u) + \ell(v)$
and $\delta(1 B, e) = u v$, there exists a unique $d \in G / B$ with $\delta(1 B, d) = u$ and
$\delta(d, e) = v$. -/
theorem existsUnique_weylDist_intermediate_one {T : TitsSystem G} {u v : T.WeylGroup}
    (huv : T.coxeterSystem.length (u * v) = T.coxeterSystem.length u + T.coxeterSystem.length v)
    {e : G ⧸ T.subgroupB} (he : weylDist T ((1 : G) : G ⧸ T.subgroupB) e = u * v) :
    ∃! d : G ⧸ T.subgroupB,
      weylDist T ((1 : G) : G ⧸ T.subgroupB) d = u ∧ weylDist T d e = v :=
  existsUnique_weylDist_intermediate huv he

private theorem smul_mem_bruhatCosetSet_of_length_add {T : TitsSystem G} {u v : T.WeylGroup}
    (huv : T.coxeterSystem.length (u * v) = T.coxeterSystem.length u + T.coxeterSystem.length v)
    (p : bruhatCosetSet T u × bruhatCosetSet T v) :
    (Quotient.out p.1.1 : G) • (p.2 : G ⧸ T.subgroupB) ∈ bruhatCosetSet T (u * v) := by
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective p.2.1
  rw [← hy, MulAction.Quotient.smul_coe, smul_eq_mul, mk_mem_bruhatCosetSet_iff,
    ← bruhatCell_mul_bruhatCell_of_length_eq T huv]
  exact Set.mul_mem_mul
    (mk_mem_bruhatCosetSet_iff.mp ((QuotientGroup.out_eq' p.1.1).symm ▸ p.1.2))
    (mk_mem_bruhatCosetSet_iff.mp (hy ▸ p.2.2))

/-- **Chamber sphere product bijection**: when $\ell(u v) = \ell(u) + \ell(v)$, left translation by
chosen coset lifts induces a bijection $S_u \times S_v \xrightarrow{\sim} S_{u v}$. -/
noncomputable def bruhatCosetProdEquiv {T : TitsSystem G} {u v : T.WeylGroup}
    (huv : T.coxeterSystem.length (u * v) = T.coxeterSystem.length u + T.coxeterSystem.length v) :
    bruhatCosetSet T u × bruhatCosetSet T v ≃ bruhatCosetSet T (u * v) :=
  Equiv.ofBijective
    (fun p ↦ ⟨(Quotient.out p.1.1 : G) • (p.2 : G ⧸ T.subgroupB),
      smul_mem_bruhatCosetSet_of_length_add huv p⟩)
    ⟨fun p₁ p₂ hp ↦ by
      have he : (Quotient.out p₁.1.1 : G) • (p₁.2 : G ⧸ T.subgroupB) =
          (Quotient.out p₂.1.1 : G) • (p₂.2 : G ⧸ T.subgroupB) := congrArg Subtype.val hp
      obtain ⟨z₀, hz₀_eq⟩ := QuotientGroup.mk_surjective
        ((Quotient.out p₁.1.1 : G) • (p₁.2 : G ⧸ T.subgroupB))
      obtain ⟨_, -, huniq⟩ := existsUnique_bruhatCosetSet_intermediate huv
        (mk_mem_bruhatCosetSet_iff.mp (hz₀_eq ▸ smul_mem_bruhatCosetSet_of_length_add huv p₁))
      have hprop : ∀ p : bruhatCosetSet T u × bruhatCosetSet T v,
          (Quotient.out p.1.1 : G) • (p.2 : G ⧸ T.subgroupB) = (z₀ : G ⧸ T.subgroupB) →
            p.1.1 ∈ bruhatCosetSet T u ∧
              ∀ x : G, (x : G ⧸ T.subgroupB) = p.1.1 → x⁻¹ * z₀ ∈ T.bruhatCell v :=
        fun p hpz ↦ ⟨p.1.2, fun x hx ↦ by
          obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective p.2.1
          have hze : ((Quotient.out p.1.1 * y) : G ⧸ T.subgroupB) = (z₀ : G ⧸ T.subgroupB) := by
            rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, hy, hpz]
          have hm := Set.mul_mem_mul
            (Set.mul_mem_mul (QuotientGroup.eq.mp (hx.trans (QuotientGroup.out_eq' p.1.1).symm))
              (mk_mem_bruhatCosetSet_iff.mp (hy ▸ p.2.2))) (QuotientGroup.eq.mp hze)
          rw [T.subgroupB_mul_bruhatCell, T.bruhatCell_mul_subgroupB] at hm
          exact (by group : (x⁻¹ * Quotient.out p.1.1) * y * ((Quotient.out p.1.1 * y)⁻¹ * z₀) =
            x⁻¹ * z₀) ▸ hm⟩
      have hd_eq : p₁.1 = p₂.1 := Subtype.ext <|
        (huniq p₁.1.1 (hprop p₁ hz₀_eq.symm)).trans
          (huniq p₂.1.1 (hprop p₂ (he.symm.trans hz₀_eq.symm))).symm
      rw [hd_eq] at he
      exact Prod.ext hd_eq (Subtype.ext (MulAction.injective (Quotient.out p₂.1.1 : G) he)),
     fun ⟨e, he⟩ ↦ by
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective e
      obtain ⟨d, ⟨hd_u, hd_v⟩, -⟩ :=
        existsUnique_bruhatCosetSet_intermediate huv (mk_mem_bruhatCosetSet_iff.mp he)
      refine ⟨(⟨d, hd_u⟩, ⟨((Quotient.out d)⁻¹ : G) • (z : G ⧸ T.subgroupB), ?_⟩),
        Subtype.ext (smul_inv_smul (Quotient.out d : G) (z : G ⧸ T.subgroupB))⟩
      simpa only [MulAction.Quotient.smul_coe, smul_eq_mul, mk_mem_bruhatCosetSet_iff] using
        hd_v (Quotient.out d) (QuotientGroup.out_eq' d)⟩

/-- Coercing `bruhatCosetProdEquiv huv p` to $G / B$ applies left translation by the chosen
representative `Quotient.out p.1.1` to `p.2`. -/
@[simp]
theorem coe_bruhatCosetProdEquiv_apply {T : TitsSystem G} {u v : T.WeylGroup}
    (huv : T.coxeterSystem.length (u * v) = T.coxeterSystem.length u + T.coxeterSystem.length v)
    (p : bruhatCosetSet T u × bruhatCosetSet T v) :
    (bruhatCosetProdEquiv huv p : G ⧸ T.subgroupB) =
      (Quotient.out p.1.1 : G) • (p.2 : G ⧸ T.subgroupB) := (rfl)

/-- **Multiplicativity of Bruhat cell indices**: if $\ell(u v) = \ell(u) + \ell(v)$, then
$q(u v) = q(u) q(v)$ unconditionally. -/
theorem bruhatCellIndex_mul_of_length_eq {T : TitsSystem G} {u v : T.WeylGroup}
    (huv : T.coxeterSystem.length (u * v) = T.coxeterSystem.length u + T.coxeterSystem.length v) :
    bruhatCellIndex T (u * v) = bruhatCellIndex T u * bruhatCellIndex T v := by
  rw [← natCard_bruhatCosetSet, ← natCard_bruhatCosetSet T u, ← natCard_bruhatCosetSet T v,
    ← Nat.card_prod]
  exact Nat.card_congr (bruhatCosetProdEquiv huv).symm

/-- **Reduced-word product formula**: for any reduced word $\omega = (s_1, \dots, s_k)$ in $S$,
$q(\mathrm{prod}(\omega)) = \prod_{i=1}^k q_{s_i}$. -/
theorem bruhatCellIndex_wordProd_of_isReduced {T : TitsSystem G} {ω : List T.simple}
    (hω : T.coxeterSystem.IsReduced ω) :
    bruhatCellIndex T (T.coxeterSystem.wordProd ω) = (ω.map (rankOneParam T)).prod := by
  induction ω with
  | nil => rw [CoxeterSystem.wordProd_nil, bruhatCellIndex_one, List.map_nil, List.prod_nil]
  | cons s ω ih =>
    have hω' : T.coxeterSystem.IsReduced ω := by simpa using hω.drop 1
    have hlen : T.coxeterSystem.length
        (T.coxeterSystem.simple s * T.coxeterSystem.wordProd ω) =
        T.coxeterSystem.length (T.coxeterSystem.simple s) +
          T.coxeterSystem.length (T.coxeterSystem.wordProd ω) := by
      rw [← T.coxeterSystem.wordProd_cons, hω.eq, T.coxeterSystem.length_simple, hω'.eq,
        List.length_cons]; omega
    rw [T.coxeterSystem.wordProd_cons, bruhatCellIndex_mul_of_length_eq hlen,
      T.coxeterSystem_simple, ← rankOneParam_def, ih hω', List.map_cons, List.prod_cons]

/-- **Inversion invariance of Bruhat cell indices**: $q(w^{-1}) = q(w)$ for every $w \in W$. -/
@[simp]
theorem bruhatCellIndex_inv (T : TitsSystem G) (w : T.WeylGroup) :
    bruhatCellIndex T w⁻¹ = bruhatCellIndex T w := by
  obtain ⟨ω, hω, rfl⟩ := T.coxeterSystem.exists_isReduced w
  have hω_rev : T.coxeterSystem.IsReduced ω.reverse := by
    rw [CoxeterSystem.IsReduced, T.coxeterSystem.wordProd_reverse, T.coxeterSystem.length_inv,
      List.length_reverse]
    exact hω.eq
  rw [← T.coxeterSystem.wordProd_reverse, bruhatCellIndex_wordProd_of_isReduced hω_rev,
    bruhatCellIndex_wordProd_of_isReduced hω, List.map_reverse, List.prod_reverse]

private theorem bruhatCellIndex_pos_of_mem_parabolic {T : TitsSystem G} {J : Set T.simple}
    (hq : ∀ s ∈ J, 0 < rankOneParam T s) {u : T.WeylGroup}
    (hu : u ∈ T.coxeterSystem.parabolic J) : 0 < bruhatCellIndex T u := by
  obtain ⟨ω, hred, hωJ, rfl⟩ := T.coxeterSystem.exists_isReduced_wordProd_eq_of_mem_parabolic hu
  rw [bruhatCellIndex_wordProd_of_isReduced hred]
  refine List.prod_pos fun x hx ↦ ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact hq s (hωJ s hs)

private theorem rankOneParam_eq_of_length_step {T : TitsSystem G} {s t : T.simple}
    {v : T.WeylGroup} (hvs : v * (s : T.WeylGroup) = (t : T.WeylGroup) * v)
    (hlen : T.coxeterSystem.length (v * (s : T.WeylGroup)) = T.coxeterSystem.length v + 1)
    (hv : 0 < bruhatCellIndex T v) : rankOneParam T s = rankOneParam T t := by
  have hvs' : T.coxeterSystem.length (v * (s : T.WeylGroup)) =
      T.coxeterSystem.length v + T.coxeterSystem.length (s : T.WeylGroup) := by
    rw [length_simple_coe T s, hlen]
  have htv' : T.coxeterSystem.length ((t : T.WeylGroup) * v) =
      T.coxeterSystem.length (t : T.WeylGroup) + T.coxeterSystem.length v := by
    rw [← hvs, length_simple_coe T t, hlen]; omega
  exact Nat.eq_of_mul_eq_mul_left hv <| (bruhatCellIndex_mul_of_length_eq hvs').symm.trans <|
    (congrArg (bruhatCellIndex T) hvs).trans <|
      (bruhatCellIndex_mul_of_length_eq htv').trans (mul_comm _ _)

/-- **Equality of parameters on conjugate simple reflections**: if $s, t \in S$ satisfy
$w s w^{-1} = t$ for some $w \in W$ with $q(w) > 0$, then $q_s = q_t$. -/
theorem rankOneParam_eq_of_conj {T : TitsSystem G} {s t : T.simple} {w : T.WeylGroup}
    (hconj : w * (s : T.WeylGroup) * w⁻¹ = (t : T.WeylGroup)) (hw : 0 < bruhatCellIndex T w) :
    rankOneParam T s = rankOneParam T t := by
  have hws : w * (s : T.WeylGroup) = (t : T.WeylGroup) * w := eq_mul_of_mul_inv_eq hconj
  have hstep := T.wordLength_mul_simple w s.2
  rw [← T.coxeterSystem_length, ← T.coxeterSystem_length] at hstep
  rcases hstep with hinc | hdec
  · exact rankOneParam_eq_of_length_step hws hinc hw
  · let u : T.WeylGroup := w * (s : T.WeylGroup)
    have hus : u * (s : T.WeylGroup) = w := T.simple_mul_simple_cancel_right w s.2
    have hut : u * (s : T.WeylGroup) = (t : T.WeylGroup) * u := by
      rw [hus]; change w = (t : T.WeylGroup) * (w * (s : T.WeylGroup))
      rw [← mul_assoc, ← hws, T.simple_mul_simple_cancel_right w s.2]
    have hlen_us : T.coxeterSystem.length (u * (s : T.WeylGroup)) =
        T.coxeterSystem.length u + 1 := by rw [hus]; exact hdec.symm
    have hq_us : bruhatCellIndex T w = bruhatCellIndex T u * rankOneParam T s :=
      hus ▸ bruhatCellIndex_mul_of_length_eq (by rw [length_simple_coe T s, hlen_us])
    refine rankOneParam_eq_of_length_step hut hlen_us ?_
    rcases Nat.eq_zero_or_pos (bruhatCellIndex T u) with hu0 | hupos
    · rw [hu0, zero_mul] at hq_us; omega
    · exact hupos

/-- When $q_r > 0$ for all $r \in S$, conjugate simple reflections satisfy $q_s = q_t$. -/
theorem rankOneParam_eq_of_conj_of_forall_pos {T : TitsSystem G} {s t : T.simple}
    {w : T.WeylGroup} (hconj : w * (s : T.WeylGroup) * w⁻¹ = (t : T.WeylGroup))
    (hq : ∀ r : T.simple, 0 < rankOneParam T r) :
    rankOneParam T s = rankOneParam T t :=
  rankOneParam_eq_of_conj hconj <| bruhatCellIndex_pos_of_mem_parabolic
    (J := Set.univ) (fun r _ ↦ hq r) (T.coxeterSystem.parabolic_univ ▸ Subgroup.mem_top w)

/-- When $[G : B] < \infty$, conjugate simple reflections satisfy $q_s = q_t$. -/
theorem rankOneParam_eq_of_conj_of_finiteIndex {T : TitsSystem G} [T.subgroupB.FiniteIndex]
    {s t : T.simple} {w : T.WeylGroup}
    (hconj : w * (s : T.WeylGroup) * w⁻¹ = (t : T.WeylGroup)) :
    rankOneParam T s = rankOneParam T t :=
  rankOneParam_eq_of_conj hconj (finite_bruhatCosetSet_iff_pos.mp (Set.toFinite _))

/-- In a finite group $G$, conjugate simple reflections satisfy $q_s = q_t$. -/
theorem rankOneParam_eq_of_conj_of_finite [Finite G] {T : TitsSystem G} {s t : T.simple}
    {w : T.WeylGroup} (hconj : w * (s : T.WeylGroup) * w⁻¹ = (t : T.WeylGroup)) :
    rankOneParam T s = rankOneParam T t :=
  rankOneParam_eq_of_conj_of_finiteIndex hconj
end MultiplicativeIndex

section ParabolicAndPoincare
variable {G : Type*} [Group G]

/-- Whenever $P_J / B$ is finite, the parabolic Weyl subgroup $W_J$ is finite. -/
theorem finite_parabolic_of_finite_quotient_standardParabolic (T : TitsSystem G) (J : Set T.simple)
    [Finite (T.standardParabolic J ⧸ T.subgroupB.subgroupOf (T.standardParabolic J))] :
    Finite (T.coxeterSystem.parabolic J) :=
  have := Finite.of_equiv _ (standardParabolicQuotientEquivSigma T J)
  Finite.of_injective
    (fun u : T.coxeterSystem.parabolic J ↦
      (⟨u, ⟨_, (bruhatCosetSet_nonempty T (u : T.WeylGroup)).some_mem⟩⟩ :
        Σ u : T.coxeterSystem.parabolic J, bruhatCosetSet T (u : T.WeylGroup)))
    fun _ _ h ↦ (Sigma.ext_iff.mp h).1

/-- Conversely, if $W_J$ is finite and $q_s > 0$ for all $s \in J$, then $P_J / B$ is finite. -/
theorem finite_quotient_standardParabolic_of_finite_parabolic {T : TitsSystem G}
    {J : Set T.simple} (hW : Finite (T.coxeterSystem.parabolic J))
    (hq : ∀ s ∈ J, 0 < rankOneParam T s) :
    Finite (T.standardParabolic J ⧸ T.subgroupB.subgroupOf (T.standardParabolic J)) :=
  have hfib : ∀ u : T.coxeterSystem.parabolic J, Finite (bruhatCosetSet T (u : T.WeylGroup)) :=
    fun u ↦ Set.finite_coe_iff.mpr
      (finite_bruhatCosetSet_iff_pos.mpr (bruhatCellIndex_pos_of_mem_parabolic hq u.2))
  @Finite.of_equiv _ _ (@Finite.instSigma _ _ hW hfib)
    (standardParabolicQuotientEquivSigma T J).symm

/-- $P_J / B$ is finite iff $W_J$ is finite and $\forall s \in J, q_s > 0$. -/
theorem finite_quotient_standardParabolic_iff {T : TitsSystem G} {J : Set T.simple} :
    Finite (T.standardParabolic J ⧸ T.subgroupB.subgroupOf (T.standardParabolic J)) ↔
      Finite (T.coxeterSystem.parabolic J) ∧ ∀ s ∈ J, 0 < rankOneParam T s := by
  refine ⟨fun _ ↦ ⟨finite_parabolic_of_finite_quotient_standardParabolic T J, fun s hs ↦ ?_⟩,
    fun ⟨hW, hq⟩ ↦ finite_quotient_standardParabolic_of_finite_parabolic hW hq⟩
  have hs_par : (s : T.WeylGroup) ∈ T.coxeterSystem.parabolic J := by
    simpa only [T.coxeterSystem_simple] using T.coxeterSystem.simple_mem_parabolic hs
  exact finite_bruhatCosetSet_iff_pos.mp (Set.finite_coe_iff.mp
    (finite_fiber_of_finite_quotient_standardParabolic T J ⟨(s : T.WeylGroup), hs_par⟩))

/-- **Parabolic Bruhat index sum formula** (`Finset` form): $[P_J : B] = \sum_{u \in W_J} q(u)$. -/
theorem index_subgroupB_subgroupOf_standardParabolic_eq_sum (T : TitsSystem G) (J : Set T.simple)
    [Finite (T.standardParabolic J ⧸ T.subgroupB.subgroupOf (T.standardParabolic J))]
    [Fintype (T.coxeterSystem.parabolic J)] :
    (T.subgroupB.subgroupOf (T.standardParabolic J)).index =
      ∑ u : T.coxeterSystem.parabolic J, bruhatCellIndex T (u : T.WeylGroup) := by
  have := finite_fiber_of_finite_quotient_standardParabolic T J
  rw [Subgroup.index, Nat.card_congr (standardParabolicQuotientEquivSigma T J), Nat.card_sigma]
  exact Finset.sum_congr rfl fun u _ ↦ natCard_bruhatCosetSet T (u : T.WeylGroup)

/-- **Parabolic Bruhat index sum formula** (`finsum` form): $[P_J : B] = \sum_{u \in W_J} q(u)$. -/
theorem index_subgroupB_subgroupOf_standardParabolic_eq_finsum (T : TitsSystem G) (J : Set T.simple)
    [Finite (T.standardParabolic J ⧸ T.subgroupB.subgroupOf (T.standardParabolic J))] :
    (T.subgroupB.subgroupOf (T.standardParabolic J)).index =
      ∑ᶠ u : T.coxeterSystem.parabolic J, bruhatCellIndex T (u : T.WeylGroup) := by
  classical
  have := finite_parabolic_of_finite_quotient_standardParabolic T J
  have : Fintype (T.coxeterSystem.parabolic J) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, index_subgroupB_subgroupOf_standardParabolic_eq_sum T J]

/-- **Parabolic tower index formula**: $[G : B] = [G : P_J] \sum_{u \in W_J} q(u)$ when $P_J / B$
is finite. -/
theorem index_subgroupB_eq_index_standardParabolic_mul_finsum (T : TitsSystem G) (J : Set T.simple)
    [Finite (T.standardParabolic J ⧸ T.subgroupB.subgroupOf (T.standardParabolic J))] :
    T.subgroupB.index = (T.standardParabolic J).index *
      ∑ᶠ u : T.coxeterSystem.parabolic J, bruhatCellIndex T (u : T.WeylGroup) := by
  rw [← index_subgroupB_subgroupOf_standardParabolic_eq_finsum T J, mul_comm]
  exact (Subgroup.relIndex_mul_index (T.subgroupB_le_standardParabolic J)).symm

/-- Whenever $W_J$ is finite and $\forall s \in J, q_s > 0$, $[P_J : B] = \sum_{u \in W_J} q(u)$. -/
theorem index_subgroupB_subgroupOf_standardParabolic_of_finite_parabolic {T : TitsSystem G}
    {J : Set T.simple} (hW : Finite (T.coxeterSystem.parabolic J))
    (hq : ∀ s ∈ J, 0 < rankOneParam T s) :
    (T.subgroupB.subgroupOf (T.standardParabolic J)).index =
      ∑ᶠ u : T.coxeterSystem.parabolic J, bruhatCellIndex T (u : T.WeylGroup) :=
  have := finite_quotient_standardParabolic_of_finite_parabolic hW hq
  index_subgroupB_subgroupOf_standardParabolic_eq_finsum T J

/-- If $q_s = q$ for all $s \in S$, then $q(w) = q^{\ell(w)}$ for all $w \in W$. -/
theorem bruhatCellIndex_eq_pow_length {T : TitsSystem G} {q : ℕ}
    (hq : ∀ s : T.simple, rankOneParam T s = q) (w : T.WeylGroup) :
    bruhatCellIndex T w = q ^ T.coxeterSystem.length w := by
  obtain ⟨ω, hω, rfl⟩ := T.coxeterSystem.exists_isReduced w
  rw [bruhatCellIndex_wordProd_of_isReduced hω, hω.eq,
    List.eq_replicate_iff.mpr ⟨List.length_map _, fun _ hx ↦ by
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx; exact hq s⟩, List.prod_replicate]

private noncomputable def quotientSubgroupBEquivQuotientUniv (T : TitsSystem G) :
    (G ⧸ T.subgroupB) ≃
      (T.standardParabolic Set.univ ⧸ T.subgroupB.subgroupOf (T.standardParabolic Set.univ)) where
  toFun := Quotient.map' (fun g ↦ ⟨g, T.standardParabolic_univ ▸ Subgroup.mem_top g⟩)
    fun _ _ h ↦ QuotientGroup.leftRel_apply.mpr
      (Subgroup.mem_subgroupOf.mpr (QuotientGroup.leftRel_apply.mp h))
  invFun := Quotient.map' Subtype.val fun _ _ h ↦ QuotientGroup.leftRel_apply.mpr
    (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h))
  left_inv c := by induction c using QuotientGroup.induction_on; rfl
  right_inv q := by induction q using QuotientGroup.induction_on; rfl

/-- If $W$ is finite and $q_s = q > 0$ for all $s \in S$, then $G / B$ is finite. -/
theorem finite_quotient_subgroupB_of_rankOneParam_eq {T : TitsSystem G} [Finite T.WeylGroup]
    {q : ℕ} (hq_pos : 0 < q) (hq : ∀ s : T.simple, rankOneParam T s = q) :
    Finite (G ⧸ T.subgroupB) :=
  have := finite_quotient_standardParabolic_of_finite_parabolic
    (J := Set.univ) inferInstance fun s _ ↦ hq s ▸ hq_pos
  Finite.of_equiv _ (quotientSubgroupBEquivQuotientUniv T).symm

/-- If $W$ is finite and $q_s = q > 0$ for all $s \in S$, then $B$ has finite index in $G$. -/
theorem finiteIndex_subgroupB_of_rankOneParam_eq {T : TitsSystem G} [Finite T.WeylGroup]
    {q : ℕ} (hq_pos : 0 < q) (hq : ∀ s : T.simple, rankOneParam T s = q) :
    T.subgroupB.FiniteIndex :=
  have := finite_quotient_subgroupB_of_rankOneParam_eq hq_pos hq
  ⟨Nat.pos_iff_ne_zero.mp (Nat.card_pos (α := G ⧸ T.subgroupB))⟩

/-- **Uniform-parameter Bruhat sum formula** (`Finset` form): $[G : B] = \sum_{w \in W} q^{\ell(w)}$
when $W$ is finite and $q_s = q > 0$. -/
theorem index_subgroupB_eq_sum_pow_length {T : TitsSystem G} [Fintype T.WeylGroup]
    {q : ℕ} (hq_pos : 0 < q) (hq : ∀ s : T.simple, rankOneParam T s = q) :
    T.subgroupB.index = ∑ w : T.WeylGroup, q ^ T.coxeterSystem.length w := by
  classical
  have := finite_quotient_standardParabolic_of_finite_parabolic
    (J := Set.univ) inferInstance fun s _ ↦ hq s ▸ hq_pos
  have : Fintype (T.coxeterSystem.parabolic (Set.univ : Set T.simple)) := Fintype.ofFinite _
  rw [Subgroup.index, Nat.card_congr (quotientSubgroupBEquivQuotientUniv T), ← Subgroup.index,
    index_subgroupB_subgroupOf_standardParabolic_eq_sum T Set.univ,
    T.coxeterSystem.sum_parabolic_univ]
  exact Finset.sum_congr rfl fun w _ ↦ bruhatCellIndex_eq_pow_length hq w

/-- **Uniform-parameter Bruhat sum formula** (`finsum` form): $[G : B] = \sum_{w \in W} q^{\ell(w)}$
when $W$ is finite and $q_s = q > 0$. -/
theorem index_subgroupB_eq_finsum_pow_length {T : TitsSystem G} [Finite T.WeylGroup]
    {q : ℕ} (hq_pos : 0 < q) (hq : ∀ s : T.simple, rankOneParam T s = q) :
    T.subgroupB.index = ∑ᶠ w : T.WeylGroup, q ^ T.coxeterSystem.length w := by
  classical
  have : Fintype T.WeylGroup := Fintype.ofFinite T.WeylGroup
  rw [finsum_eq_sum_of_fintype, index_subgroupB_eq_sum_pow_length hq_pos hq]

/-- **Poincaré polynomial specialization**: if $W$ is finite and $q_s = q > 0$ for all $s \in S$,
then $[G : B] = P_W(q)$. -/
theorem natCast_index_subgroupB_eq_eval_poincarePolynomial {T : TitsSystem G} [Finite T.WeylGroup]
    {q : ℕ} (hq_pos : 0 < q) (hq : ∀ s : T.simple, rankOneParam T s = q) :
    (T.subgroupB.index : ℤ) = (TauCeti.poincarePolynomial T.coxeterSystem).eval (q : ℤ) := by
  classical
  have : Fintype T.WeylGroup := Fintype.ofFinite T.WeylGroup
  rw [index_subgroupB_eq_sum_pow_length hq_pos hq, TauCeti.eval_poincarePolynomial, Nat.cast_sum]
  exact Finset.sum_congr rfl fun w _ ↦ Nat.cast_pow q (T.coxeterSystem.length w)
end ParabolicAndPoincare

end PaperLib.TitsSystem

namespace PaperLib

open TauCeti

section GeneralLinearPoincare
open Matrix

/-- Over any field $k$ with $\lvert k^\times \rvert \ge 2$, every simple reflection of
`TauCeti.glTitsSystem k n` has rank-one index parameter equal to `Nat.card k` ($0$ when $k$ is
infinite). -/
theorem glTitsSystem_rankOneParam_eq_natCard {k : Type*} [Field k] [Nontrivial kˣ] {n : ℕ}
    (s : (glTitsSystem k n).simple) :
    PaperLib.TitsSystem.rankOneParam (glTitsSystem k n) s = Nat.card k := by
  rcases s with ⟨w, hw⟩; rw [glTitsSystem_simple] at hw; obtain ⟨i, rfl⟩ := hw
  rw [PaperLib.TitsSystem.rankOneParam_def, ← PaperLib.TitsSystem.natCard_bruhatCosetSet]
  let eQ : (GL (Fin (n + 1)) k ⧸ (glTitsSystem k n).subgroupB) ≃
      (GL (Fin (n + 1)) k ⧸ upperTriangularGroup (Fin (n + 1)) k) :=
    { toFun := Quotient.map' id fun _ _ h ↦ QuotientGroup.leftRel_apply.mpr
        (glTitsSystem_subgroupB k n ▸ QuotientGroup.leftRel_apply.mp h)
      invFun := Quotient.map' id fun _ _ h ↦ QuotientGroup.leftRel_apply.mpr
        ((glTitsSystem_subgroupB k n).symm ▸ QuotientGroup.leftRel_apply.mp h)
      left_inv := fun c ↦ by induction c using QuotientGroup.induction_on; rfl
      right_inv := fun q ↦ by induction q using QuotientGroup.induction_on; rfl }
  have hmem : ∀ c : GL (Fin (n + 1)) k ⧸ (glTitsSystem k n).subgroupB,
      c ∈ PaperLib.TitsSystem.bruhatCosetSet (glTitsSystem k n)
          (QuotientGroup.mk (glTitsSystemSimpleRep k n i)) ↔
        eQ c ∈ TauCeti.bruhatCell k (Equiv.swap i.castSucc i.succ) := fun c ↦ by
    induction c using QuotientGroup.induction_on with | H g =>
    change ((g : GL (Fin (n + 1)) k ⧸ (glTitsSystem k n).subgroupB) ∈ _) ↔
      ((g : GL (Fin (n + 1)) k ⧸ upperTriangularGroup (Fin (n + 1)) k) ∈
        TauCeti.bruhatCell k (Equiv.swap i.castSucc i.succ))
    rw [PaperLib.TitsSystem.mk_mem_bruhatCosetSet_iff, (glTitsSystem k n).bruhatCell_mk,
      coe_glTitsSystemSimpleRep, glTitsSystem_subgroupB,
      TauCeti.mem_doubleCoset_permutationGL_iff, TauCeti.mem_bruhatCell_iff]
    refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
    rw [QuotientGroup.eq]
    exact ⟨fun ⟨b, hb, hgb⟩ ↦ hgb ▸
        (by group : b = (j * permutationGL (k := k) (Equiv.swap i.castSucc i.succ))⁻¹ *
          (j * permutationGL (k := k) (Equiv.swap i.castSucc i.succ) * b)) ▸ hb,
      fun hb ↦ ⟨(j * permutationGL (k := k) (Equiv.swap i.castSucc i.succ))⁻¹ * g, hb,
        (mul_inv_cancel_left _ _).symm⟩⟩
  have hσ : Equiv.swap i.castSucc i.succ = (permCoxeterSystem (n + 1)).simple i := by
    rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap]; congr 1
    exacts [Fin.ext (by simp [BraidGroup.val_strand]),
      Fin.ext (by simp [BraidGroup.val_strandSucc])]
  rw [Nat.card_congr (eQ.subtypeEquiv hmem), TauCeti.natCard_bruhatCell_eq_pow_length, hσ,
    CoxeterSystem.length_simple, pow_one]

/-- Over a finite field $\mathbb{F}$ with $\lvert \mathbb{F}^\times \rvert \ge 2$, every simple
reflection $s \in S$ of $\mathrm{GL}_{n+1}(\mathbb{F})$ has $q_s = \lvert \mathbb{F} \rvert$. -/
theorem glTitsSystem_rankOneParam {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [Nontrivial 𝔽ˣ] {n : ℕ}
    (s : (glTitsSystem 𝔽 n).simple) :
    PaperLib.TitsSystem.rankOneParam (glTitsSystem 𝔽 n) s = Fintype.card 𝔽 := by
  rw [glTitsSystem_rankOneParam_eq_natCard, Nat.card_eq_fintype_card]

/-- Over a finite field $\mathbb{F}$ with $\lvert \mathbb{F}^\times \rvert \ge 2$, every $w \in W$
of $\mathrm{GL}_{n+1}(\mathbb{F})$ satisfies $q(w) = \lvert \mathbb{F} \rvert^{\ell(w)}$. -/
theorem glTitsSystem_bruhatCellIndex {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [Nontrivial 𝔽ˣ] {n : ℕ}
    (w : (glTitsSystem 𝔽 n).WeylGroup) :
    TitsSystem.bruhatCellIndex (glTitsSystem 𝔽 n) w =
      (Fintype.card 𝔽) ^ (glTitsSystem 𝔽 n).coxeterSystem.length w :=
  PaperLib.TitsSystem.bruhatCellIndex_eq_pow_length glTitsSystem_rankOneParam w

/-- Over a finite field $\mathbb{F}$ with $\lvert \mathbb{F}^\times \rvert \ge 2$,
$[\mathrm{GL}_{n+1}(\mathbb{F}) : B] = \sum_{w \in W} \lvert \mathbb{F} \rvert^{\ell(w)}$. -/
theorem glTitsSystem_index_subgroupB_eq_finsum (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] [Nontrivial 𝔽ˣ]
    (n : ℕ) : (glTitsSystem 𝔽 n).subgroupB.index =
      ∑ᶠ w : (glTitsSystem 𝔽 n).WeylGroup,
        (Fintype.card 𝔽) ^ (glTitsSystem 𝔽 n).coxeterSystem.length w :=
  PaperLib.TitsSystem.index_subgroupB_eq_finsum_pow_length Fintype.card_pos
    glTitsSystem_rankOneParam

/-- **Poincaré formula for $\mathrm{GL}_{n+1}(\mathbb{F})$**:
$[\mathrm{GL}_{n+1}(\mathbb{F}) : B] = P_W(\lvert \mathbb{F} \rvert)$. -/
theorem glTitsSystem_index_subgroupB_eq_poincare (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽]
    [Nontrivial 𝔽ˣ] (n : ℕ) : ((glTitsSystem 𝔽 n).subgroupB.index : ℤ) =
      (poincarePolynomial (glTitsSystem 𝔽 n).coxeterSystem).eval (Fintype.card 𝔽 : ℤ) :=
  PaperLib.TitsSystem.natCast_index_subgroupB_eq_eval_poincarePolynomial Fintype.card_pos
    glTitsSystem_rankOneParam

private instance instUniqueGLTitsSystemSimpleOne (k : Type*) [Field k] [Nontrivial kˣ] :
    Unique (glTitsSystem k 1).simple where
  default := ⟨QuotientGroup.mk (glTitsSystemSimpleRep k 1 0), by
    rw [glTitsSystem_simple]; exact ⟨0, rfl⟩⟩
  uniq s := by
    rcases s with ⟨w, hw⟩; rw [glTitsSystem_simple] at hw; obtain ⟨i, rfl⟩ := hw
    exact Subsingleton.elim i 0 ▸ rfl

/-- On $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$, the single simple reflection satisfies $q_s = 3$. -/
theorem glTitsSystem_zmod3_rankOneParam (s : (glTitsSystem (ZMod 3) 1).simple) :
    PaperLib.TitsSystem.rankOneParam (glTitsSystem (ZMod 3) 1) s = 3 := by
  rw [glTitsSystem_rankOneParam, ZMod.card]

/-- On $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$, the Borel subgroup has index $4$. -/
theorem glTitsSystem_zmod3_index_subgroupB :
    (glTitsSystem (ZMod 3) 1).subgroupB.index = 4 := by
  have heval := glTitsSystem_index_subgroupB_eq_poincare (ZMod 3) 1
  rw [poincarePolynomial_of_unique_index, ZMod.card, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_X] at heval
  exact_mod_cast heval

/-- Domain-authentic nontrivial positive witness on $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$. -/
theorem exists_nontrivial_rankOneParam_pos :
    ∃ (T : TitsSystem (GL (Fin 2) (ZMod 3))) (s : T.simple),
      Nontrivial (GL (Fin 2) (ZMod 3)) ∧ PaperLib.TitsSystem.rankOneParam T s = 3 ∧
        (T.subgroupB.subgroupOf (T.standardParabolic {s})).index = 4 ∧ T.subgroupB.index = 4 := by
  let T := glTitsSystem (ZMod 3) 1; let s : T.simple := default
  have hs3 : PaperLib.TitsSystem.rankOneParam T s = 3 := glTitsSystem_zmod3_rankOneParam s
  have hP : (T.subgroupB.subgroupOf (T.standardParabolic {s})).index = 4 := by
    rw [PaperLib.TitsSystem.index_subgroupB_subgroupOf_standardParabolic_singleton
      (by omega : 0 < PaperLib.TitsSystem.rankOneParam T s), hs3]
  exact ⟨T, s, nontrivial_gl_fin_succ (ZMod 3) 1, hs3, hP, glTitsSystem_zmod3_index_subgroupB⟩

/-- Domain-authentic nontrivial negative witness on $\mathrm{GL}_2(\mathbb{Q})$ showing $q_s = 0$
and totalized $[P_{\{s\}} : B] = 0 \ne 1 + q_s$ when $P_{\{s\}} / B$ is infinite. -/
theorem exists_nontrivial_rankOneParam_eq_zero :
    ∃ (T : TitsSystem (GL (Fin 2) ℚ)) (s : T.simple),
      Nontrivial (GL (Fin 2) ℚ) ∧ PaperLib.TitsSystem.rankOneParam T s = 0 ∧
        ¬ (PaperLib.TitsSystem.bruhatCosetSet T (s : T.WeylGroup)).Finite ∧
        ¬ Finite (T.standardParabolic {s} ⧸ T.subgroupB.subgroupOf (T.standardParabolic {s})) ∧
        (T.subgroupB.subgroupOf (T.standardParabolic {s})).index = 0 := by
  have : Nontrivial ℚˣ := ⟨⟨1, -1, fun h ↦ by norm_num at h⟩⟩
  let T := glTitsSystem ℚ 1; let s : T.simple := default
  have hs0 : PaperLib.TitsSystem.rankOneParam T s = 0 := by
    rw [glTitsSystem_rankOneParam_eq_natCard, Nat.card_eq_zero_of_infinite]
  have hnot_par :
      ¬ Finite (T.standardParabolic {s} ⧸ T.subgroupB.subgroupOf (T.standardParabolic {s})) :=
    fun hf ↦ absurd (PaperLib.TitsSystem.finite_quotient_standardParabolic_singleton_iff.mp hf)
      (by omega)
  have : Infinite (T.standardParabolic {s} ⧸ T.subgroupB.subgroupOf (T.standardParabolic {s})) :=
    not_finite_iff_infinite.mp hnot_par
  exact ⟨T, s, nontrivial_gl_fin_succ ℚ 1, hs0,
    fun hf ↦ absurd (PaperLib.TitsSystem.finite_bruhatCosetSet_iff_pos.mp hf)
      (by rw [← PaperLib.TitsSystem.rankOneParam_def]; omega),
    hnot_par, Nat.card_eq_zero_of_infinite⟩

end GeneralLinearPoincare

end PaperLib
