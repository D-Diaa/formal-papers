module

public import PaperLib.Topology.Baire.SemiNbhdDiag
public import PaperLib.Topology.Compactness.FeeblyCompact
public import PaperLib.Topology.Homeomorph.Homogeneous

/-!
# Partible Relation Families, P-Automorphisms, and Normal Square Functors

This module develops partible families of semi-neighborhoods of the diagonal, preservation of
partibility under relational composition and closure/iteration operators (on quasi-regular
spaces), the automorphism group $\mathrm{Aut}_{\mathcal{P}}(X)$ and $\mathcal{P}$-homogeneity,
and normal square functors $\mathfrak{Q}$ with the standard examples
$\mathfrak{Q}_d, \mathfrak{Q}_v, \mathfrak{Q}_h, \mathfrak{Q}_s, \mathfrak{Q}_a$ and increment
$\mathfrak{Q}^+$.

## Main declarations

- `TopologicalSpace.IsPartibleDiagFamily`,
  `TopologicalSpace.isPartibleDiagFamily_semiNbhdDiagSet`,
  `TopologicalSpace.isPartibleDiagFamily_comp`,
  `TopologicalSpace.IsQuasiregularSpace.exists_disjoint_open_closure_subset_dense`,
  `TopologicalSpace.exists_closure_diagImage_subset_of_isPartibleDiagFamily`, and partibility
  preservation lemmas.
- `TopologicalSpace.diagAutGroup`, `TopologicalSpace.IsDiagHomogeneous`, monotonicity under
  diagonal operators, and `TopologicalSpace.diagAutGroup_semiNbhdDiagSet`.
- `TopologicalSpace.NormalSquareFunctor`, `TopologicalSpace.nsfDense`,
  `TopologicalSpace.nsfVert`, `TopologicalSpace.nsfHoriz`, `TopologicalSpace.nsfSection`,
  `TopologicalSpace.nsfAll`, `TopologicalSpace.NormalSquareFunctor.succ`, local characterizations,
  and order inequalities.

## Axioms

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Set Filter Topology

namespace TopologicalSpace

universe u

/-! ### 1. Partible Families and $\mathcal{P}$-Automorphisms -/

section PartibleAndAut

/-- A family $\mathcal{P} \subseteq \mathfrak{S}(X)$ is *partible* if for every pairwise disjoint
indexed family $(U_\alpha)_{\alpha \in A}$ of nonempty open sets in $X$ and every choice
$(P_\alpha)_{\alpha \in A}$ in $\mathcal{P}$, there exist $P \in \mathcal{P}$ and nonempty open
sets $(V_\alpha)_{\alpha \in A}$ with $V_\alpha \subseteq U_\alpha \subseteq \overline{V_\alpha}$,
$P(V_\alpha) \subseteq U_\alpha$, and $P(x) \subseteq P_\alpha(x)$ for all $x \in V_\alpha$. -/
def IsPartibleDiagFamily {X : Type u} [TopologicalSpace X] (ℱ : Set (Set (X × X))) : Prop :=
  ∀ {A : Type u} (U : A → Set X) (P : A → Set (X × X)),
    (∀ α, IsOpen (U α) ∧ (U α).Nonempty) → Pairwise (fun α β ↦ Disjoint (U α) (U β)) →
    (∀ α, P α ∈ ℱ) →
    ∃ Q ∈ ℱ, ∃ V : A → Set X, ∀ α, IsOpen (V α) ∧ (V α).Nonempty ∧
      V α ⊆ U α ∧ U α ⊆ closure (V α) ∧ diagImage Q (V α) ⊆ U α ∧
      ∀ x ∈ V α, diagSlice Q x ⊆ diagSlice (P α) x

theorem isPartibleDiagFamily_def {X : Type u} [TopologicalSpace X] (ℱ : Set (Set (X × X))) :
    IsPartibleDiagFamily ℱ = ∀ {A : Type u} (U : A → Set X) (P : A → Set (X × X)),
      (∀ α, IsOpen (U α) ∧ (U α).Nonempty) → Pairwise (fun α β ↦ Disjoint (U α) (U β)) →
      (∀ α, P α ∈ ℱ) → ∃ Q ∈ ℱ, ∃ V : A → Set X, ∀ α, IsOpen (V α) ∧ (V α).Nonempty ∧
        V α ⊆ U α ∧ U α ⊆ closure (V α) ∧ diagImage Q (V α) ⊆ U α ∧
        ∀ x ∈ V α, diagSlice Q x ⊆ diagSlice (P α) x := by rfl

@[simp, grind =] theorem isPartibleDiagFamily_iff {X : Type u} [TopologicalSpace X]
    {ℱ : Set (Set (X × X))} :
    IsPartibleDiagFamily ℱ ↔ ∀ {A : Type u} (U : A → Set X) (P : A → Set (X × X)),
      (∀ α, IsOpen (U α) ∧ (U α).Nonempty) → Pairwise (fun α β ↦ Disjoint (U α) (U β)) →
      (∀ α, P α ∈ ℱ) → ∃ Q ∈ ℱ, ∃ V : A → Set X, ∀ α, IsOpen (V α) ∧ (V α).Nonempty ∧
        V α ⊆ U α ∧ U α ⊆ closure (V α) ∧ diagImage Q (V α) ⊆ U α ∧
        ∀ x ∈ V α, diagSlice Q x ⊆ diagSlice (P α) x := by rfl

/-- For every topological space $X$, the full family $\mathfrak{S}(X)$ is partible. -/
theorem isPartibleDiagFamily_semiNbhdDiagSet (X : Type u) [TopologicalSpace X] :
    IsPartibleDiagFamily (semiNbhdDiagSet X) := by
  rw [isPartibleDiagFamily_iff]; intro A U P hU hdisj hP
  let Q : Set (X × X) := {q : X × X | ∀ α, q.1 ∈ U α → q.2 ∈ U α ∩ diagSlice (P α) q.1}
  have hQ : Q ∈ semiNbhdDiagSet X := by
    rw [mem_semiNbhdDiagSet_iff, isSemiNbhdDiag_iff_mem_nhds]; intro x
    by_cases hx : ∃ α, x ∈ U α
    · obtain ⟨α, hxα⟩ := hx
      have hnhdsP := isSemiNbhdDiag_iff_mem_nhds.mp (mem_semiNbhdDiagSet_iff.mp (hP α)) x
      refine Filter.mem_of_superset (inter_mem ((hU α).1.mem_nhds hxα) hnhdsP) ?_
      intro y ⟨hyU, hyP⟩
      rw [mem_diagSlice_iff]
      intro β hxβ
      have hαβ : α = β := by by_contra hne; exact (hdisj hne).le_bot ⟨hxα, hxβ⟩
      subst hαβ; exact ⟨hyU, hyP⟩
    · push Not at hx; convert univ_mem using 1; ext y; simp [Q, hx]
  refine ⟨Q, hQ, U, fun α ↦ ⟨(hU α).1, (hU α).2, Subset.rfl, subset_closure, ?_, ?_⟩⟩
  · intro y hy; obtain ⟨x, hxU, hxyQ⟩ := mem_diagImage_iff.mp hy; exact (hxyQ α hxU).1
  · intro x hxU y hyQ; exact ((mem_diagSlice_iff.mp hyQ) α hxU).2

/-- Pairwise relational composition of two partible families is partible. -/
theorem isPartibleDiagFamily_comp {X : Type u} [TopologicalSpace X]
    {ℱ 𝒢 : Set (Set (X × X))} (hℱ : IsPartibleDiagFamily ℱ) (h𝒢 : IsPartibleDiagFamily 𝒢) :
    IsPartibleDiagFamily {R : Set (X × X) | ∃ P ∈ ℱ, ∃ Q ∈ 𝒢, diagComp P Q = R} := by
  classical
  rw [isPartibleDiagFamily_iff]; intro A U R hU hdisj hR
  choose P hP Q hQ hPQR using fun α ↦ hR α
  obtain ⟨Q₀, hQ₀, W, hW⟩ := isPartibleDiagFamily_iff.mp h𝒢 U Q hU hdisj hQ
  obtain ⟨P₀, hP₀, V, hV⟩ := isPartibleDiagFamily_iff.mp hℱ W P
    (fun α ↦ ⟨(hW α).1, (hW α).2.1⟩)
    (fun α β hne ↦ (hdisj hne).mono (hW α).2.2.1 (hW β).2.2.1) hP
  refine ⟨diagComp P₀ Q₀, ⟨P₀, hP₀, Q₀, hQ₀, rfl⟩, V, fun α ↦ ?_⟩
  obtain ⟨hVo, hVne, hVW, hWclV, hP₀VW, hP₀P⟩ := hV α
  obtain ⟨_, _, hWU, hUclW, hQ₀WU, hQ₀Q⟩ := hW α
  refine ⟨hVo, hVne, hVW.trans hWU,
    hUclW.trans ((closure_mono hWclV).trans isClosed_closure.closure_subset), ?_, ?_⟩
  · rw [diagImage_diagComp]; exact (diagImage_mono Subset.rfl hP₀VW).trans hQ₀WU
  · intro x hxV y hy; rw [← hPQR α]; rw [diagSlice_diagComp] at hy ⊢
    obtain ⟨z, hxz, hzy⟩ := mem_diagImage_iff.mp hy
    exact mem_diagImage_iff.mpr ⟨z, hP₀P x hxV hxz,
      mem_diagSlice_iff.mp (hQ₀Q z
        (hP₀VW (mem_diagImage_iff.mpr ⟨x, hxV, mem_diagSlice_iff.mp hxz⟩))
        (mem_diagSlice_iff.mpr hzy))⟩

/-- In a quasiregular space $X$, every nonempty open set $U$ contains a family $\gamma$ of
nonempty open sets with pairwise disjoint closures inside $U$ whose union is dense in $U$. -/
theorem IsQuasiregularSpace.exists_disjoint_open_closure_subset_dense
    {X : Type u} [TopologicalSpace X] (hX : IsQuasiregularSpace X)
    {U : Set X} (hUo : IsOpen U) (_hUne : U.Nonempty) :
    ∃ γ : Set (Set X), (∀ V ∈ γ, IsOpen V ∧ V.Nonempty ∧ closure V ⊆ U) ∧
      γ.PairwiseDisjoint id ∧ γ.PairwiseDisjoint closure ∧ ⋃₀ γ ⊆ U ∧ U ⊆ closure (⋃₀ γ) := by
  let ν : Set (Set X) := {V : Set X | IsOpen V ∧ V.Nonempty ∧ closure V ⊆ U}
  let ℭ : Set (Set (Set X)) := {c : Set (Set X) | c ⊆ ν ∧ c.PairwiseDisjoint closure}
  obtain ⟨γ, hγm⟩ := zorn_subset ℭ fun K hK hchain ↦ ⟨⋃₀ K,
    ⟨sUnion_subset fun c hc ↦ (hK hc).1, fun V ⟨c₁, hc₁, hVc₁⟩ W ⟨c₂, hc₂, hWc₂⟩ hne ↦ by
      rcases hchain.total hc₁ hc₂ with h12 | h21
      · exact (hK hc₂).2 (h12 hVc₁) hWc₂ hne
      · exact (hK hc₁).2 hVc₁ (h21 hWc₂) hne⟩, fun _ hc ↦ subset_sUnion_of_mem hc⟩
  obtain ⟨hγν, hγdisj_cl⟩ := hγm.prop
  have hγdisj : γ.PairwiseDisjoint id :=
    fun V hV W hW hne ↦ (hγdisj_cl hV hW hne).mono subset_closure subset_closure
  refine ⟨γ, fun V hV ↦ hγν hV, hγdisj, hγdisj_cl,
    sUnion_subset fun V hV ↦ subset_closure.trans (hγν hV).2.2,
    fun x hxU ↦ by_contra fun hxnc ↦ ?_⟩
  obtain ⟨V₀, hV₀o, hV₀ne, hV₀cl⟩ :=
    isQuasiregularSpace_iff.mp hX _ (hUo.sdiff isClosed_closure) ⟨x, hxU, hxnc⟩
  have hdisj_cl₀ : Disjoint (closure V₀) (closure (⋃₀ γ)) := disjoint_left.mpr fun y hyV₀ hyUγ ↦
    (hV₀cl hyV₀).2 hyUγ
  have hγins : insert V₀ γ ∈ ℭ := ⟨insert_subset ⟨hV₀o, hV₀ne, hV₀cl.trans Set.sdiff_subset⟩ hγν,
    hγdisj_cl.insert fun W hW _ ↦ hdisj_cl₀.mono_right (closure_mono (subset_sUnion_of_mem hW))⟩
  obtain ⟨y, hy⟩ := hV₀ne
  exact (hdisj_cl₀.mono subset_closure subset_closure).le_bot ⟨hy, subset_sUnion_of_mem
    (hγm.eq_of_subset hγins (subset_insert V₀ γ) ▸ mem_insert V₀ γ) hy⟩

/-- Strengthened partibility in quasiregular spaces yielding
$\overline{P}(V_\alpha) \subseteq U_\alpha$. -/
theorem exists_closure_diagImage_subset_of_isPartibleDiagFamily
    {X : Type u} [TopologicalSpace X] (hX : IsQuasiregularSpace X)
    {ℱ : Set (Set (X × X))} (hℱ : IsPartibleDiagFamily ℱ)
    {A : Type u} (U : A → Set X) (P : A → Set (X × X))
    (hU : ∀ α, IsOpen (U α) ∧ (U α).Nonempty)
    (hdisj : Pairwise (fun α β ↦ Disjoint (U α) (U β))) (hP : ∀ α, P α ∈ ℱ) :
    ∃ Q ∈ ℱ, ∃ V : A → Set X, ∀ α, IsOpen (V α) ∧ (V α).Nonempty ∧
      V α ⊆ U α ∧ U α ⊆ closure (V α) ∧ diagImage (closure Q) (V α) ⊆ U α ∧
      ∀ x ∈ V α, diagSlice Q x ⊆ diagSlice (P α) x := by
  classical
  choose γ hγprop hγdisj _ _ hγdense using
    fun α ↦ hX.exists_disjoint_open_closure_subset_dense (hU α).1 (hU α).2
  let B := Σ α : A, {W : Set X // W ∈ γ α}
  have hWopen : ∀ b : B, IsOpen b.2.1 ∧ b.2.1.Nonempty :=
    fun b ↦ ⟨(hγprop b.1 b.2.1 b.2.2).1, (hγprop b.1 b.2.1 b.2.2).2.1⟩
  have hWdisj : Pairwise (fun b₁ b₂ : B ↦ Disjoint b₁.2.1 b₂.2.1) := by
    rintro ⟨α₁, W₁, hW₁⟩ ⟨α₂, W₂, hW₂⟩ hne
    by_cases hα : α₁ = α₂
    · subst hα; exact hγdisj α₁ hW₁ hW₂ fun h ↦ hne (Sigma.ext rfl (heq_of_eq (Subtype.ext h)))
    · exact (hdisj hα).mono ((hγprop α₁ W₁ hW₁).2.2.trans' subset_closure)
        ((hγprop α₂ W₂ hW₂).2.2.trans' subset_closure)
  obtain ⟨Q, hQ, V₀, hV₀⟩ :=
    isPartibleDiagFamily_iff.mp hℱ (fun b : B ↦ b.2.1) (fun b : B ↦ P b.1) hWopen hWdisj
      (fun b ↦ hP b.1)
  refine ⟨Q, hQ, fun α ↦ ⋃ W : {W : Set X // W ∈ γ α}, V₀ ⟨α, W⟩, fun α ↦ ?_⟩
  obtain ⟨x₀, hx₀U⟩ := (hU α).2
  obtain ⟨_, ⟨_, ⟨W₀, hW₀γ, _⟩⟩⟩ := mem_closure_iff.mp (hγdense α hx₀U) (U α) (hU α).1 hx₀U
  refine ⟨isOpen_iUnion fun W ↦ (hV₀ ⟨α, W⟩).1,
    (hV₀ ⟨α, ⟨W₀, hW₀γ⟩⟩).2.1.mono (subset_iUnion (fun W ↦ V₀ ⟨α, W⟩) ⟨W₀, hW₀γ⟩),
    iUnion_subset fun W ↦
      (hV₀ ⟨α, W⟩).2.2.1.trans (subset_closure.trans (hγprop α W.1 W.2).2.2),
    (hγdense α).trans ((closure_mono (sUnion_subset fun W hW ↦ ((hV₀ ⟨α, ⟨W, hW⟩⟩).2.2.2.1).trans
      (closure_mono (subset_iUnion (fun W' ↦ V₀ ⟨α, W'⟩) ⟨W, hW⟩)))).trans
      isClosed_closure.closure_subset), ?_, ?_⟩
  · intro y hy; obtain ⟨x, hxV, hxy⟩ := mem_diagImage_iff.mp hy
    obtain ⟨W, hxVW⟩ := mem_iUnion.mp hxV
    have hycl : y ∈ diagSlice (closure Q) x := mem_diagSlice_iff.mpr hxy
    rw [diagSlice_closure_eq_biInter_nhds] at hycl
    exact (hγprop α W.1 W.2).2.2 ((closure_mono (hV₀ ⟨α, W⟩).2.2.2.2.1)
      (mem_iInter₂.mp hycl _ ((hV₀ ⟨α, W⟩).1.mem_nhds hxVW)))
  · intro x hxV; obtain ⟨W, hxVW⟩ := mem_iUnion.mp hxV; exact (hV₀ ⟨α, W⟩).2.2.2.2.2 x hxVW

/-- Partibility of $\mathsf{P}_+(\mathcal{P})$, $\mathsf{P}_n(\mathcal{P})$,
$\mathsf{P}^v(\mathcal{P})$, $\mathsf{P}^c(\mathcal{P})$, $\mathsf{P}_+^c(\mathcal{P})$,
and $\mathsf{P}_n^c(\mathcal{P})$ ($n < \omega$). -/
theorem isPartibleDiagFamily_diagPlus {X : Type u} [TopologicalSpace X]
    {ℱ : Set (Set (X × X))} (hℱ : IsPartibleDiagFamily ℱ) :
    IsPartibleDiagFamily (diagPlus ℱ) := by
  rw [diagPlus_def]; exact isPartibleDiagFamily_comp (isPartibleDiagFamily_semiNbhdDiagSet X) hℱ

private lemma isPartibleDiagFamily_iter_nat_aux {X : Type u} [TopologicalSpace X]
    {cl : Set (X × X) → Set (X × X)}
    {seqEval : Ordinal.{u} → (Ordinal.{u} → Set (X × X)) → Set (X × X)}
    {iter : Ordinal.{u} → Set (Set (X × X)) → Set (Set (X × X))}
    (hiter : ∀ γ ℱ R, R ∈ iter γ ℱ ↔ ∃ S, (∀ α < γ, S α ∈ ℱ) ∧ seqEval γ S = R)
    (h0 : ∀ ℱ, iter 0 ℱ = {∅}) (h1 : ∀ ℱ, iter 1 ℱ = cl '' ℱ)
    (hs : ∀ {β : Ordinal.{u}}, β ≠ 0 →
      ∀ S, seqEval (β + 1) S = cl (diagComp (seqEval β S) (S β)))
    (hmono : ∀ {γ : Ordinal.{u}} {S T : Ordinal.{u} → Set (X × X)},
      (∀ α < γ, S α ⊆ T α) → seqEval γ S ⊆ seqEval γ T)
    (hclp : ∀ 𝒢 : Set (Set (X × X)), IsPartibleDiagFamily 𝒢 → IsPartibleDiagFamily (cl '' 𝒢))
    {ℱ : Set (Set (X × X))} (hℱ : IsPartibleDiagFamily ℱ) (n : ℕ) :
    IsPartibleDiagFamily (iter (n : Ordinal.{u}) ℱ) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, h0, isPartibleDiagFamily_iff]; intro A U _ hU _ _
    refine ⟨∅, mem_singleton _, U, fun α ↦ ⟨(hU α).1, (hU α).2, Subset.rfl, subset_closure,
      fun _ h ↦ by simp [diagImage_def] at h, fun _ _ _ h ↦ by simp at h⟩⟩
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; rw [zero_add, Nat.cast_one, h1]; exact hclp ℱ hℱ
    · have hm0 : (m : Ordinal.{u}) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have hsucc : iter ((m + 1 : ℕ) : Ordinal.{u}) ℱ =
          cl '' {R | ∃ P ∈ iter (m : Ordinal.{u}) ℱ, ∃ Q ∈ ℱ, diagComp P Q = R} := by
        rw [Nat.cast_add, Nat.cast_one]; ext R; simp only [hiter, mem_image]; constructor
        · rintro ⟨S, hS, rfl⟩; rw [hs hm0]
          exact ⟨_, ⟨seqEval (m : Ordinal.{u}) S,
            ⟨S, fun α hα ↦ hS α (hα.trans (Order.lt_add_one_iff.mpr le_rfl)), rfl⟩,
            S (m : Ordinal.{u}), hS _ (Order.lt_add_one_iff.mpr le_rfl), rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨S, hS, rfl⟩, Q, hQ, rfl⟩, rfl⟩
          refine ⟨fun α ↦ if α < (m : Ordinal.{u}) then S α else Q, fun α _ ↦ by
            dsimp only; split_ifs with hlt
            · exact hS α hlt
            · exact hQ, ?_⟩
          rw [hs hm0]
          have hcongr := Subset.antisymm
            (hmono (γ := (m : Ordinal.{u}))
              (S := fun α ↦ if α < (m : Ordinal.{u}) then S α else Q)
              (T := S) fun α hα ↦ by simp [hα])
            (hmono (γ := (m : Ordinal.{u})) (S := S)
              (T := fun α ↦ if α < (m : Ordinal.{u}) then S α else Q)
              fun α hα ↦ by simp [hα])
          rw [hcongr]; simp
      rw [hsucc]; exact hclp _ (isPartibleDiagFamily_comp ih hℱ)

theorem isPartibleDiagFamily_diagIter_nat {X : Type u} [TopologicalSpace X]
    {ℱ : Set (Set (X × X))} (hℱ : IsPartibleDiagFamily ℱ) (n : ℕ) :
    IsPartibleDiagFamily (diagIter (n : Ordinal.{u}) ℱ) :=
  isPartibleDiagFamily_iter_nat_aux (cl := id) (seqEval := diagSeqEval) (iter := diagIter)
    (fun _ _ _ ↦ mem_diagIter_iff) diagIter_zero (fun ℱ ↦ by rw [diagIter_one, image_id])
    diagSeqEval_add_one_of_ne_zero (fun h ↦ diagSeqEval_mono h)
    (fun _ h ↦ by rwa [image_id]) hℱ n

theorem isPartibleDiagFamily_diagVert {X : Type u} [TopologicalSpace X]
    (hX : IsQuasiregularSpace X) {ℱ : Set (Set (X × X))} (hℱ : IsPartibleDiagFamily ℱ) :
    IsPartibleDiagFamily (diagVert ℱ) := by
  classical
  rw [isPartibleDiagFamily_iff]; intro A U R hU hdisj hR
  choose P hP hPR using fun α ↦ mem_diagVert_iff.mp (hR α)
  obtain ⟨Q, hQ, V, hV⟩ :=
    exists_closure_diagImage_subset_of_isPartibleDiagFamily hX hℱ U P hU hdisj hP
  refine ⟨vertClosure Q, mem_diagVert_iff.mpr ⟨Q, hQ, rfl⟩, V, fun α ↦ ?_⟩
  obtain ⟨hVo, hVne, hVU, hUclV, hclQVU, hQP⟩ := hV α
  refine ⟨hVo, hVne, hVU, hUclV,
    (diagImage_mono (vertClosure_subset_closure Q) Subset.rfl).trans hclQVU, fun x hxV ↦ ?_⟩
  rw [← hPR α, diagSlice_vertClosure, diagSlice_vertClosure]; exact closure_mono (hQP x hxV)

theorem isPartibleDiagFamily_diagClos {X : Type u} [TopologicalSpace X]
    (hX : IsQuasiregularSpace X) {ℱ : Set (Set (X × X))} (hℱ : IsPartibleDiagFamily ℱ) :
    IsPartibleDiagFamily (diagClos ℱ) := by
  classical
  rw [isPartibleDiagFamily_iff]; intro A U R hU hdisj hR
  choose P hP hPR using fun α ↦ mem_diagClos_iff.mp (hR α)
  obtain ⟨Q, hQ, V, hV⟩ :=
    exists_closure_diagImage_subset_of_isPartibleDiagFamily hX hℱ U P hU hdisj hP
  refine ⟨closure Q, mem_diagClos_iff.mpr ⟨Q, hQ, rfl⟩, V, fun α ↦ ?_⟩
  obtain ⟨hVo, hVne, hVU, hUclV, hclQVU, hQP⟩ := hV α
  refine ⟨hVo, hVne, hVU, hUclV, hclQVU, fun x hxV y hy ↦ ?_⟩
  rw [← hPR α]; rw [diagSlice_closure_eq_biInter_nhds] at hy ⊢
  refine mem_iInter₂.mpr fun W hW ↦ closure_mono (fun z hz ↦ ?_)
    (mem_iInter₂.mp hy (W ∩ V α) (inter_mem hW (hVo.mem_nhds hxV)))
  obtain ⟨w, ⟨hwW, hwV⟩, hwz⟩ := mem_diagImage_iff.mp hz
  exact mem_diagImage_iff.mpr
    ⟨w, hwW, mem_diagSlice_iff.mp (hQP w hwV (mem_diagSlice_iff.mpr hwz))⟩

theorem isPartibleDiagFamily_diagPlusClos {X : Type u} [TopologicalSpace X]
    (hX : IsQuasiregularSpace X) {ℱ : Set (Set (X × X))} (hℱ : IsPartibleDiagFamily ℱ) :
    IsPartibleDiagFamily (diagPlusClos ℱ) := by
  rw [diagPlusClos_def]; exact isPartibleDiagFamily_diagVert hX (isPartibleDiagFamily_diagPlus hℱ)

theorem isPartibleDiagFamily_diagClosIter_nat {X : Type u} [TopologicalSpace X]
    (hX : IsQuasiregularSpace X) {ℱ : Set (Set (X × X))} (hℱ : IsPartibleDiagFamily ℱ) (n : ℕ) :
    IsPartibleDiagFamily (diagClosIter (n : Ordinal.{u}) ℱ) :=
  isPartibleDiagFamily_iter_nat_aux (cl := closure) (seqEval := diagClosSeqEval)
    (iter := diagClosIter) (fun _ _ _ ↦ mem_diagClosIter_iff) diagClosIter_zero
    (fun ℱ ↦ by rw [diagClosIter_one, diagClos_def]) diagClosSeqEval_add_one_of_ne_zero
    (fun h ↦ diagClosSeqEval_mono h)
    (fun _ h ↦ by rw [← diagClos_def]; exact isPartibleDiagFamily_diagClos hX h) hℱ n

/-- Subgroup $\mathrm{Aut}_{\mathcal{P}}(X) \le X \simeq_t X$ of self-homeomorphisms preserving
$\mathcal{P}$ under both forward and inverse product action. -/
def diagAutGroup {X : Type*} [TopologicalSpace X]
    (ℱ : Set (Set (X × X))) : Subgroup (X ≃ₜ X) where
  carrier := {f : X ≃ₜ X | ∀ P ∈ ℱ, Prod.map f f '' P ∈ ℱ ∧ Prod.map f.symm f.symm '' P ∈ ℱ}
  mul_mem' {f g} hf hg P hP := by
    have hfg : Prod.map (⇑(f * g)) (⇑(f * g)) '' P = Prod.map f f '' (Prod.map g g '' P) := by
      rw [← image_comp]; rfl
    have hgfinv : Prod.map (⇑(f * g).symm) (⇑(f * g).symm) '' P =
        Prod.map g.symm g.symm '' (Prod.map f.symm f.symm '' P) := by
      rw [← image_comp]; rfl
    rw [hfg, hgfinv]; exact ⟨(hf _ (hg P hP).1).1, (hg _ (hf P hP).2).2⟩
  one_mem' P hP := by
    have hid : Prod.map (⇑(1 : X ≃ₜ X)) (⇑(1 : X ≃ₜ X)) = id := by ext ⟨x, y⟩ <;> rfl
    have hids : Prod.map (⇑(1 : X ≃ₜ X).symm) (⇑(1 : X ≃ₜ X).symm) = id := by ext ⟨x, y⟩ <;> rfl
    simp [hid, hids, hP]
  inv_mem' {f} hf P hP := ⟨(hf P hP).2, (hf P hP).1⟩

@[simp, grind =] theorem mem_diagAutGroup_iff {X : Type*} [TopologicalSpace X]
    {ℱ : Set (Set (X × X))} {f : X ≃ₜ X} :
    f ∈ diagAutGroup ℱ ↔
      ∀ P ∈ ℱ, Prod.map f f '' P ∈ ℱ ∧ Prod.map f.symm f.symm '' P ∈ ℱ := by rfl

/-- A space $X$ is *$\mathcal{P}$-homogeneous* if $\mathrm{Aut}_{\mathcal{P}}(X)$ acts
transitively on $X$. -/
def IsDiagHomogeneous (X : Type*) [TopologicalSpace X] (ℱ : Set (Set (X × X))) : Prop :=
  ∀ x y : X, ∃ f ∈ diagAutGroup ℱ, f x = y

theorem isDiagHomogeneous_def (X : Type*) [TopologicalSpace X] (ℱ : Set (Set (X × X))) :
    IsDiagHomogeneous X ℱ = ∀ x y : X, ∃ f ∈ diagAutGroup ℱ, f x = y := by rfl

theorem isDiagHomogeneous_iff {X : Type*} [TopologicalSpace X] {ℱ : Set (Set (X × X))} :
    IsDiagHomogeneous X ℱ ↔ ∀ x y : X, ∃ f ∈ diagAutGroup ℱ, f x = y := by rfl

theorem IsDiagHomogeneous.mono {X : Type*} [TopologicalSpace X]
    {ℱ 𝒢 : Set (Set (X × X))} (h : diagAutGroup ℱ ≤ diagAutGroup 𝒢)
    (hX : IsDiagHomogeneous X ℱ) : IsDiagHomogeneous X 𝒢 :=
  fun x y ↦ let ⟨f, hf, hxy⟩ := isDiagHomogeneous_iff.mp hX x y; ⟨f, h hf, hxy⟩

private lemma prodMap_homeomorph_diagSlice {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) (P : Set (X × X)) (y : Y) :
    diagSlice (Prod.map f f '' P) y = f '' diagSlice P (f.symm y) := by
  ext z; simp only [mem_diagSlice_iff, mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  exact ⟨fun ⟨_, b, hab, h1, h2⟩ ↦ ⟨b, (f.eq_symm_apply.mpr h1) ▸ hab, h2⟩,
    fun ⟨b, hb, hb'⟩ ↦ ⟨f.symm y, b, hb, f.apply_symm_apply y, hb'⟩⟩

private lemma prodMap_homeomorph_isSemiNbhdDiag {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y)
    {P : Set (X × X)} (hP : IsSemiNbhdDiag P) : IsSemiNbhdDiag (Prod.map f f '' P) := by
  rw [isSemiNbhdDiag_iff_mem_nhds] at hP ⊢; intro y; rw [prodMap_homeomorph_diagSlice]
  simpa [f.apply_symm_apply y] using f.isOpenMap.image_mem_nhds (hP (f.symm y))

/-- Every self-homeomorphism preserves $\mathfrak{S}(X)$, so
$\mathrm{Aut}_{\mathfrak{S}(X)}(X) = \top$. -/
@[simp] theorem diagAutGroup_semiNbhdDiagSet (X : Type*) [TopologicalSpace X] :
    diagAutGroup (semiNbhdDiagSet X) = ⊤ := by
  rw [eq_top_iff]; intro f _ P hP
  exact ⟨mem_semiNbhdDiagSet_iff.mpr
      (prodMap_homeomorph_isSemiNbhdDiag f (mem_semiNbhdDiagSet_iff.mp hP)),
    mem_semiNbhdDiagSet_iff.mpr
      (prodMap_homeomorph_isSemiNbhdDiag f.symm (mem_semiNbhdDiagSet_iff.mp hP))⟩

private lemma prodMap_homeomorph_vertClosure {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) (P : Set (X × X)) :
    Prod.map f f '' vertClosure P = vertClosure (Prod.map f f '' P) := by
  ext ⟨y₁, y₂⟩; simp only [mem_vertClosure_iff, prodMap_homeomorph_diagSlice, ← f.image_closure,
    mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  exact ⟨fun ⟨_, b, hab, h1, h2⟩ ↦ ⟨b, (f.eq_symm_apply.mpr h1) ▸ hab, h2⟩,
    fun ⟨b, hb, hb'⟩ ↦ ⟨f.symm y₁, b, hb, f.apply_symm_apply y₁, hb'⟩⟩

private lemma prodMap_homeomorph_diagComp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) (P Q : Set (X × X)) :
    Prod.map f f '' diagComp P Q = diagComp (Prod.map f f '' P) (Prod.map f f '' Q) := by
  ext ⟨y₁, y₂⟩
  simp only [mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq, mem_diagComp_iff]
  exact ⟨fun ⟨a, b, ⟨z, haz, hzb⟩, hya, hyb⟩ ↦
      ⟨f z, ⟨a, z, haz, hya, rfl⟩, ⟨z, b, hzb, rfl, hyb⟩⟩,
    fun ⟨_, ⟨a, z₁, haz, hya, hw₁⟩, ⟨z₂, b, hzb, hw₂, hyb⟩⟩ ↦ by
      have hz := f.injective (hw₁.trans hw₂.symm)
      subst hz; exact ⟨a, b, ⟨z₁, haz, hzb⟩, hya, hyb⟩⟩

private lemma prodMap_homeomorph_closure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) (A : Set (X × X)) :
    Prod.map f f '' closure A = closure (Prod.map f f '' A) := by
  have heq : Prod.map (⇑f) (⇑f) = ⇑(f.prodCongr f) := by ext ⟨x, y⟩ <;> rfl
  rw [heq, (f.prodCongr f).image_closure]

private lemma diagAutGroup_le_image {X : Type u} [TopologicalSpace X]
    {op : Set (X × X) → Set (X × X)}
    (hop : ∀ (f : X ≃ₜ X) A, Prod.map f f '' op A = op (Prod.map f f '' A))
    (ℱ : Set (Set (X × X))) : diagAutGroup ℱ ≤ diagAutGroup (op '' ℱ) := by
  rintro f hf _ ⟨P, hP, rfl⟩; obtain ⟨hfP, hfsP⟩ := mem_diagAutGroup_iff.mp hf P hP
  rw [hop f, hop f.symm]; exact ⟨⟨_, hfP, rfl⟩, ⟨_, hfsP, rfl⟩⟩

private lemma diagAutGroup_le_iter_aux {X : Type u} [TopologicalSpace X]
    {cl : Set (X × X) → Set (X × X)}
    {seqEval : Ordinal.{u} → (Ordinal.{u} → Set (X × X)) → Set (X × X)}
    {iter : Ordinal.{u} → Set (Set (X × X)) → Set (Set (X × X))}
    (hiter : ∀ γ ℱ R, R ∈ iter γ ℱ ↔ ∃ S, (∀ α < γ, S α ∈ ℱ) ∧ seqEval γ S = R)
    (h0 : ∀ S, seqEval 0 S = ∅) (h1 : ∀ S, seqEval 1 S = cl (S 0))
    (hs : ∀ {β : Ordinal.{u}}, β ≠ 0 →
      ∀ S, seqEval (β + 1) S = cl (diagComp (seqEval β S) (S β)))
    (hl : ∀ {β : Ordinal.{u}}, Order.IsSuccLimit β →
      ∀ S, seqEval β S = cl (⋃ α : {α : Ordinal.{u} // α < β}, seqEval α.1 S))
    (hcl : ∀ (f : X ≃ₜ X) A, Prod.map f f '' cl A = cl (Prod.map f f '' A))
    (α : Ordinal.{u}) (ℱ : Set (Set (X × X))) :
    diagAutGroup ℱ ≤ diagAutGroup (iter α ℱ) := by
  have hev : ∀ (f : X ≃ₜ X) γ S,
      Prod.map f f '' seqEval γ S = seqEval γ (fun δ ↦ Prod.map f f '' S δ) := by
    intro f γ S; induction γ using Ordinal.limitRecOn with
    | zero => simp [h0]
    | add_one β ih =>
      by_cases hβ : β = 0
      · subst hβ; rw [zero_add, h1, h1, hcl]
      · rw [hs hβ, hs hβ, hcl, prodMap_homeomorph_diagComp f, ih]
    | limit β hlim ih =>
      rw [hl hlim, hl hlim, hcl, image_iUnion]
      exact congrArg cl (iUnion_congr fun α ↦ ih α.1 α.2)
  rintro f hf _ hR; obtain ⟨S, hS, rfl⟩ := (hiter _ _ _).mp hR
  exact ⟨(hiter _ _ _).mpr ⟨_, fun β hβ ↦ (mem_diagAutGroup_iff.mp hf _ (hS β hβ)).1,
      (hev f α S).symm⟩,
    (hiter _ _ _).mpr ⟨_, fun β hβ ↦ (mem_diagAutGroup_iff.mp hf _ (hS β hβ)).2,
      (hev f.symm α S).symm⟩⟩

/-- Monotonicity of $\mathrm{Aut}_{\mathcal{P}}(X)$ under $\mathsf{P}^e$, $\mathsf{P}^v$,
$\mathsf{P}^c$, $\mathsf{P}_+$, $\mathsf{P}_+^c$, $\mathsf{P}_\alpha$, and
$\mathsf{P}_\alpha^c$. -/
theorem diagAutGroup_le_diagUpper {X : Type u} [TopologicalSpace X] (ℱ : Set (Set (X × X))) :
    diagAutGroup ℱ ≤ diagAutGroup (diagUpper ℱ) := by
  intro f hf R hR; obtain ⟨hRn, P, hP, hPR⟩ := mem_diagUpper_iff.mp hR
  obtain ⟨hfP, hfsP⟩ := mem_diagAutGroup_iff.mp hf P hP
  exact ⟨mem_diagUpper_iff.mpr ⟨prodMap_homeomorph_isSemiNbhdDiag f hRn, _, hfP, image_mono hPR⟩,
    mem_diagUpper_iff.mpr ⟨prodMap_homeomorph_isSemiNbhdDiag f.symm hRn, _, hfsP, image_mono hPR⟩⟩

theorem diagAutGroup_le_diagVert {X : Type u} [TopologicalSpace X] (ℱ : Set (Set (X × X))) :
    diagAutGroup ℱ ≤ diagAutGroup (diagVert ℱ) := by
  rw [diagVert_def]; exact diagAutGroup_le_image (fun f ↦ prodMap_homeomorph_vertClosure f) ℱ

theorem diagAutGroup_le_diagClos {X : Type u} [TopologicalSpace X] (ℱ : Set (Set (X × X))) :
    diagAutGroup ℱ ≤ diagAutGroup (diagClos ℱ) := by
  rw [diagClos_def]; exact diagAutGroup_le_image (fun f ↦ prodMap_homeomorph_closure f) ℱ

theorem diagAutGroup_le_diagPlus {X : Type u} [TopologicalSpace X] (ℱ : Set (Set (X × X))) :
    diagAutGroup ℱ ≤ diagAutGroup (diagPlus ℱ) := by
  intro f hf R hR; obtain ⟨Q, hQ, P, hP, rfl⟩ := mem_diagPlus_iff.mp hR
  obtain ⟨hfP, hfsP⟩ := mem_diagAutGroup_iff.mp hf P hP
  obtain ⟨hfQ, hfsQ⟩ :=
    mem_diagAutGroup_iff.mp (diagAutGroup_semiNbhdDiagSet X ▸ Subgroup.mem_top f) Q hQ
  rw [prodMap_homeomorph_diagComp f, prodMap_homeomorph_diagComp f.symm]
  exact ⟨mem_diagPlus_iff.mpr ⟨_, hfQ, _, hfP, rfl⟩, mem_diagPlus_iff.mpr ⟨_, hfsQ, _, hfsP, rfl⟩⟩

theorem diagAutGroup_le_diagPlusClos {X : Type u} [TopologicalSpace X] (ℱ : Set (Set (X × X))) :
    diagAutGroup ℱ ≤ diagAutGroup (diagPlusClos ℱ) := by
  rw [diagPlusClos_def]; exact (diagAutGroup_le_diagPlus ℱ).trans (diagAutGroup_le_diagVert _)

theorem diagAutGroup_le_diagIter {X : Type u} [TopologicalSpace X]
    (α : Ordinal.{u}) (ℱ : Set (Set (X × X))) :
    diagAutGroup ℱ ≤ diagAutGroup (diagIter α ℱ) :=
  diagAutGroup_le_iter_aux (cl := id) (seqEval := diagSeqEval) (iter := diagIter)
    (fun _ _ _ ↦ mem_diagIter_iff) diagSeqEval_zero diagSeqEval_one
    diagSeqEval_add_one_of_ne_zero diagSeqEval_of_isSuccLimit (fun _ _ ↦ rfl) α ℱ

theorem diagAutGroup_le_diagClosIter {X : Type u} [TopologicalSpace X]
    (α : Ordinal.{u}) (ℱ : Set (Set (X × X))) :
    diagAutGroup ℱ ≤ diagAutGroup (diagClosIter α ℱ) :=
  diagAutGroup_le_iter_aux (cl := closure) (seqEval := diagClosSeqEval) (iter := diagClosIter)
    (fun _ _ _ ↦ mem_diagClosIter_iff) diagClosSeqEval_zero diagClosSeqEval_one
    diagClosSeqEval_add_one_of_ne_zero diagClosSeqEval_of_isSuccLimit
    (fun f ↦ prodMap_homeomorph_closure f) α ℱ

/-- Topological homogeneity implies $\mathfrak{S}(X)$-homogeneity. -/
theorem isDiagHomogeneous_semiNbhdDiagSet_of_isTopologicallyHomogeneous
    (X : Type*) [TopologicalSpace X] [IsTopologicallyHomogeneous X] :
    IsDiagHomogeneous X (semiNbhdDiagSet X) := by
  rw [isDiagHomogeneous_iff, diagAutGroup_semiNbhdDiagSet]; intro x y
  obtain ⟨f, hf⟩ := IsTopologicallyHomogeneous.exists_homeomorph_apply_eq x y
  exact ⟨f, Subgroup.mem_top f, hf⟩

end PartibleAndAut

/-! ### 2. Normal Square Functors -/

section NormalSquareFunctors

/-- A *normal square functor* $\mathfrak{Q}$ assigns to every topological space $X$ a family
$\mathfrak{Q}(X)$ of nonempty dense subsets of $X \times X$ that is homeomorphism-invariant,
respects restriction to nonempty open subspaces, and is upward closed. -/
structure NormalSquareFunctor.{v} where
  /-- Assignment of nonempty dense subsets of $X \times X$ to each space $X$. -/
  functor : ∀ (X : Type v) [TopologicalSpace X], Set (Set (X × X))
  /-- Nonemptiness of $\mathfrak{Q}(X)$ on nonempty spaces $X$. -/
  nonempty : ∀ {X : Type v} [TopologicalSpace X] [Nonempty X], (functor X).Nonempty
  /-- Every member of $\mathfrak{Q}(X)$ is nonempty. -/
  nonempty_of_mem : ∀ {X : Type v} [TopologicalSpace X] {S : Set (X × X)},
    S ∈ functor X → S.Nonempty
  /-- Homeomorphism invariance $(Q_1)$. -/
  map_homeomorph : ∀ {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y),
    functor Y = (fun P ↦ Prod.map f f '' P) '' functor X
  /-- Open subspace restriction $(Q_2)$. -/
  map_isOpen : ∀ {X : Type v} [TopologicalSpace X] {U : Set X},
    IsOpen U → U.Nonempty → functor U = diagFamilyRestrict (functor X) U
  /-- Upward closure $(Q_3)$. -/
  upward_closed : ∀ {X : Type v} [TopologicalSpace X] {S Q : Set (X × X)},
    S ∈ functor X → S ⊆ Q → Q ∈ functor X
  /-- Density $(Q_4)$. -/
  dense_of_mem : ∀ {X : Type v} [TopologicalSpace X] {S : Set (X × X)},
    S ∈ functor X → closure S = univ

@[ext] theorem NormalSquareFunctor.ext {𝔔₁ 𝔔₂ : NormalSquareFunctor.{u}}
    (h : 𝔔₁.functor = 𝔔₂.functor) : 𝔔₁ = 𝔔₂ := by
  cases 𝔔₁; cases 𝔔₂; congr

/-- Order $\mathfrak{Q}_1 \preccurlyeq \mathfrak{Q}_2$ on normal square functors defined by
$\mathfrak{Q}_2(X) \subseteq \mathfrak{Q}_1(X)$ for every space $X$. -/
instance : PartialOrder NormalSquareFunctor.{u} where
  le 𝔔₁ 𝔔₂ := ∀ (X : Type u) [TopologicalSpace X], 𝔔₂.functor X ⊆ 𝔔₁.functor X
  le_refl _ _ _ := Subset.rfl
  le_trans _ _ _ h12 h23 X _ := (h23 X).trans (h12 X)
  le_antisymm _ _ h12 h21 :=
    NormalSquareFunctor.ext (funext fun X ↦ funext fun _ ↦ Subset.antisymm (h21 X) (h12 X))

theorem normalSquareFunctor_le_iff {𝔔₁ 𝔔₂ : NormalSquareFunctor.{u}} :
    𝔔₁ ≤ 𝔔₂ ↔ ∀ (X : Type u) [TopologicalSpace X], 𝔔₂.functor X ⊆ 𝔔₁.functor X := by rfl

private lemma prodMap_homeomorph_univ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) : Prod.map f f '' (univ : Set (X × X)) = univ := by
  rw [image_univ]; ext ⟨y₁, y₂⟩
  exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨(f.symm y₁, f.symm y₂), by simp [Prod.map_apply]⟩⟩

private lemma prodMap_homeomorph_symm_image {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X ≃ₜ Y) (Q : Set (Y × Y)) :
    Prod.map f f '' (Prod.map f.symm f.symm '' Q) = Q := by
  ext ⟨y₁, y₂⟩; simp [Prod.map_apply]

private def diagExtendBoth {X : Type*} (U : Set X) (Q : Set (U × U)) : Set (X × X) :=
  Prod.map (Subtype.val : U → X) (Subtype.val : U → X) '' Q ∪ (U ×ˢ U)ᶜ

private lemma diagRestrict_diagExtendBoth {X : Type*} (U : Set X) (Q : Set (U × U)) :
    diagRestrict (diagExtendBoth U Q) U = Q := by
  ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; simp [diagExtendBoth, mem_diagRestrict_iff, hx, hy]

private lemma nsf_map_homeomorph_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) {SX : Set (Set (X × X))} {SY : Set (Set (Y × Y))}
    (hf : ∀ S ∈ SX, Prod.map f f '' S ∈ SY)
    (hfsym : ∀ Q ∈ SY, Prod.map f.symm f.symm '' Q ∈ SX) :
    SY = (fun P ↦ Prod.map f f '' P) '' SX := by
  ext Q; simp only [mem_image]
  exact ⟨fun hQ ↦ ⟨_, hfsym Q hQ, prodMap_homeomorph_symm_image f Q⟩,
    fun ⟨S, hS, hSQ⟩ ↦ hSQ ▸ hf S hS⟩

private lemma nsf_map_isOpen_eq {X : Type*} {U : Set X}
    {SX : Set (Set (X × X))} {SU : Set (Set (U × U))}
    (hext : ∀ Q ∈ SU, diagExtendBoth U Q ∈ SX)
    (hres : ∀ S ∈ SX, diagRestrict S U ∈ SU) :
    SU = diagFamilyRestrict SX U := by
  ext Q; simp only [mem_diagFamilyRestrict_iff]
  exact ⟨fun hQ ↦ ⟨diagExtendBoth _ Q, hext Q hQ, diagRestrict_diagExtendBoth _ Q⟩,
    fun ⟨S, hS, hSQ⟩ ↦ hSQ ▸ hres S hS⟩

private lemma nsfDense_map {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (g : A ≃ₜ B) {S : Set (A × A)} (h : S.Nonempty ∧ closure S = univ) :
    (Prod.map g g '' S).Nonempty ∧ closure (Prod.map g g '' S) = univ :=
  ⟨h.1.image _, by rw [← prodMap_homeomorph_closure g, h.2, prodMap_homeomorph_univ]⟩

/-- Dense normal square functor $\mathfrak{Q}_d$: nonempty dense subsets of $X \times X$. -/
def nsfDense : NormalSquareFunctor.{u} where
  functor X _ := {S | S.Nonempty ∧ closure S = univ}
  nonempty {X} _ _ := ⟨univ, ⟨univ_nonempty, closure_univ⟩⟩
  nonempty_of_mem h := h.1
  map_homeomorph f := nsf_map_homeomorph_eq f (fun _ h ↦ nsfDense_map f h)
    (fun _ h ↦ nsfDense_map f.symm h)
  map_isOpen := fun {_} _ {U} hU ⟨u, hu⟩ ↦ nsf_map_isOpen_eq
    (fun {Q} h ↦ by
      have hopen := hU.isOpenEmbedding_subtypeVal.prodMap hU.isOpenEmbedding_subtypeVal
      refine ⟨(h.1.image _).mono subset_union_left, eq_univ_of_univ_subset ?_⟩
      rintro ⟨x, y⟩ _; by_cases hxy : (x, y) ∈ U ×ˢ U
      · apply closure_mono subset_union_left
        have hp : ((⟨x, hxy.1⟩ : U), (⟨y, hxy.2⟩ : U)) ∈ closure Q := h.2 ▸ mem_univ _
        rwa [hopen.isInducing.closure_eq_preimage_closure_image] at hp
      · exact subset_closure (Or.inr hxy))
    (fun {S} h ↦ by
      have hopen := hU.isOpenEmbedding_subtypeVal.prodMap hU.isOpenEmbedding_subtypeVal
      obtain ⟨p, hpU, hpP⟩ :=
        mem_closure_iff.mp (h.2 ▸ mem_univ (u, u)) (U ×ˢ U) (hU.prod hU) ⟨hu, hu⟩
      have himg := image_diagRestrict S U; rw [diagRestrict_def] at himg
      refine ⟨⟨((⟨p.1, hpU.1⟩ : U), (⟨p.2, hpU.2⟩ : U)), mem_diagRestrict_iff.mpr hpP⟩, ?_⟩
      rw [diagRestrict_def, hopen.isInducing.closure_eq_preimage_closure_image, himg,
        eq_univ_iff_forall]
      rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; rw [mem_preimage, Prod.map_apply, mem_closure_iff]
      intro W hW hxyW
      obtain ⟨q, hqW, hqP⟩ := mem_closure_iff.mp (h.2 ▸ mem_univ (x, y)) (W ∩ U ×ˢ U)
        (hW.inter (hU.prod hU)) ⟨hxyW, hx, hy⟩
      exact ⟨q, hqW.1, hqP, hqW.2⟩)
  upward_closed h hSQ := ⟨h.1.mono hSQ, eq_univ_of_univ_subset (h.2 ▸ closure_mono hSQ)⟩
  dense_of_mem h := h.2

@[simp, grind =] theorem mem_nsfDense_iff {X : Type u} [TopologicalSpace X] {S : Set (X × X)} :
    S ∈ nsfDense.functor X ↔ S.Nonempty ∧ closure S = univ := by rfl

private lemma swap_prodMap_image {A B : Type*} (swap : Bool) (g : A → B) (R : Set (A × A)) :
    (if swap then SetRel.inv (Prod.map g g '' R) else Prod.map g g '' R) =
      Prod.map g g '' (if swap then SetRel.inv R else R) := by
  cases swap
  · rfl
  · ext ⟨y₁, y₂⟩; simp only [ite_true, SetRel.mem_inv, mem_image, Prod.exists, Prod.map_apply,
      Prod.mk.injEq]
    exact ⟨fun ⟨a, b, hab, h1, h2⟩ ↦ ⟨b, a, hab, h2, h1⟩,
      fun ⟨a, b, hab, h1, h2⟩ ↦ ⟨b, a, hab, h2, h1⟩⟩

private lemma nsfSliceDense_map {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (swap : Bool) (g : A ≃ₜ B) {S : Set (A × A)}
    (h : S.Nonempty ∧ ∀ x : A, closure (diagSlice (if swap then SetRel.inv S else S) x) = univ) :
    (Prod.map g g '' S).Nonempty ∧
      ∀ y : B, closure (diagSlice
        (if swap then SetRel.inv (Prod.map g g '' S) else Prod.map g g '' S) y) = univ :=
  ⟨h.1.image _, fun y ↦ by rw [swap_prodMap_image swap g _,
    prodMap_homeomorph_diagSlice, ← g.image_closure, h.2, image_univ, g.surjective.range_eq]⟩

private def nsfSliceDense (swap : Bool) : NormalSquareFunctor.{u} where
  functor X _ :=
    {S | S.Nonempty ∧ ∀ x : X, closure (diagSlice (if swap then SetRel.inv S else S) x) = univ}
  nonempty {X} _ _ := ⟨univ, ⟨univ_nonempty, fun _ ↦ by cases swap <;> simp [diagSlice_def]⟩⟩
  nonempty_of_mem h := h.1
  map_homeomorph f := nsf_map_homeomorph_eq f (fun _ h ↦ nsfSliceDense_map swap f h)
    (fun _ h ↦ nsfSliceDense_map swap f.symm h)
  map_isOpen := fun {_} _ {U} hU ⟨u, hu⟩ ↦ nsf_map_isOpen_eq
    (fun {Q} h ↦ ⟨(h.1.image _).mono subset_union_left, fun x ↦ by
      by_cases hx : x ∈ U
      · have hsub : (Subtype.val : U → _) ''
            diagSlice (if swap then SetRel.inv Q else Q) ⟨x, hx⟩ ⊆ diagSlice
              (if swap then SetRel.inv (diagExtendBoth U Q) else diagExtendBoth U Q) x := by
          rintro _ ⟨⟨y, hy⟩, hyQ, rfl⟩; cases swap
          · exact mem_diagSlice_iff.mpr
              (Or.inl ⟨(⟨x, hx⟩, ⟨y, hy⟩), mem_diagSlice_iff.mp hyQ, rfl⟩)
          · exact mem_diagSlice_iff.mpr
              (Or.inl ⟨(⟨y, hy⟩, ⟨x, hx⟩), SetRel.mem_inv.mp (mem_diagSlice_iff.mp hyQ), rfl⟩)
        have hclU : U ⊆ closure (diagSlice
            (if swap then SetRel.inv (diagExtendBoth U Q) else diagExtendBoth U Q) x) := by
          intro y hyU
          have hyQ : ⟨y, hyU⟩ ∈ closure (diagSlice (if swap then SetRel.inv Q else Q) ⟨x, hx⟩) :=
            h.2 ⟨x, hx⟩ ▸ mem_univ _
          rw [hU.isOpenEmbedding_subtypeVal.isInducing.closure_eq_preimage_closure_image] at hyQ
          exact closure_mono hsub hyQ
        have hUc : Uᶜ ⊆ closure (diagSlice
            (if swap then SetRel.inv (diagExtendBoth U Q) else diagExtendBoth U Q) x) :=
          fun y hyn ↦ subset_closure (by
            cases swap <;>
              exact mem_diagSlice_iff.mpr (Or.inr fun hxy ↦ hyn (by simp_all)))
        exact eq_univ_of_univ_subset ((union_compl_self U).symm ▸ union_subset hclU hUc)
      · have huniv : diagSlice (if swap then SetRel.inv (diagExtendBoth U Q) else
            diagExtendBoth U Q) x = univ := by
          cases swap <;> (ext y; simp [mem_diagSlice_iff, diagExtendBoth, hx])
        rw [huniv, closure_univ]⟩)
    (fun {S} h ↦ by
      obtain ⟨y₀, hy₀U, hy₀P⟩ := mem_closure_iff.mp (h.2 u ▸ mem_univ u) U hU hu
      have hne : (diagRestrict S U).Nonempty := by
        cases swap
        · exact ⟨(⟨u, hu⟩, ⟨y₀, hy₀U⟩), mem_diagRestrict_iff.mpr (mem_diagSlice_iff.mp hy₀P)⟩
        · exact ⟨(⟨y₀, hy₀U⟩, ⟨u, hu⟩),
            mem_diagRestrict_iff.mpr (SetRel.mem_inv.mp (mem_diagSlice_iff.mp hy₀P))⟩
      refine ⟨hne, fun x ↦ ?_⟩
      have hsl : diagSlice (if swap then SetRel.inv (diagRestrict S U) else diagRestrict S U) x =
          (Subtype.val : U → _) ⁻¹' diagSlice (if swap then SetRel.inv S else S) x.1 := by
        cases swap <;> (ext; simp)
      rw [hsl, hU.isOpenEmbedding_subtypeVal.isInducing.closure_eq_preimage_closure_image,
        image_preimage_eq_inter_range, Subtype.range_coe, eq_univ_iff_forall]
      intro y; rw [mem_preimage, mem_closure_iff]; intro W hW hyW
      obtain ⟨z, hzW, hzP⟩ := mem_closure_iff.mp (h.2 x.1 ▸ mem_univ y.1) (W ∩ U) (hW.inter hU)
        ⟨hyW, y.2⟩
      exact ⟨z, hzW.1, hzP, hzW.2⟩)
  upward_closed h hSQ := ⟨h.1.mono hSQ, fun x ↦ eq_univ_of_univ_subset (h.2 x ▸ closure_mono (by
    split_ifs
    · exact diagSlice_mono (fun _ hp ↦ SetRel.mem_inv.mpr (hSQ (SetRel.mem_inv.mp hp))) x
    · exact diagSlice_mono hSQ x))⟩
  dense_of_mem h := by
    cases swap
    · exact eq_univ_of_univ_subset fun ⟨x, y⟩ _ ↦
        vertClosure_subset_closure _ (mem_vertClosure_iff.mpr (h.2 x ▸ mem_univ y))
    · rw [eq_univ_iff_forall]; rintro ⟨x, y⟩; rw [mem_closure_iff]; intro W hW hxyW
      obtain ⟨U, V, hU, _, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hW x y hxyW
      obtain ⟨z, hzU, hzy⟩ := mem_closure_iff.mp (h.2 y ▸ mem_univ x) U hU hxU
      exact ⟨(z, y), hUV ⟨hzU, hyV⟩, SetRel.mem_inv.mp (mem_diagSlice_iff.mp hzy)⟩

/-- Vertical normal square functor $\mathfrak{Q}_v$: relations with every vertical slice dense. -/
def nsfVert : NormalSquareFunctor.{u} := nsfSliceDense.{u} false

@[simp, grind =] theorem mem_nsfVert_iff {X : Type u} [TopologicalSpace X] {S : Set (X × X)} :
    S ∈ nsfVert.functor X ↔ S.Nonempty ∧ ∀ x : X, closure (diagSlice S x) = univ := by rfl

/-- Horizontal normal square functor $\mathfrak{Q}_h$: relations with every horizontal slice
dense. -/
def nsfHoriz : NormalSquareFunctor.{u} := nsfSliceDense.{u} true

@[simp, grind =] theorem mem_nsfHoriz_iff {X : Type u} [TopologicalSpace X] {S : Set (X × X)} :
    S ∈ nsfHoriz.functor X ↔
      S.Nonempty ∧ ∀ x : X, closure (diagSlice (SetRel.inv S) x) = univ := by rfl

private lemma nsfSection_map {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (g : A ≃ₜ B) {S : Set (A × A)}
    (h : S.Nonempty ∧ ∃ M : Set A, closure M = univ ∧ M ×ˢ univ ⊆ S) :
    (Prod.map g g '' S).Nonempty ∧
      ∃ M : Set B, closure M = univ ∧ M ×ˢ univ ⊆ Prod.map g g '' S :=
  let ⟨M, hMcl, hMP⟩ := h.2
  ⟨h.1.image _, g '' M,
    by rw [← g.image_closure, hMcl, image_univ, g.surjective.range_eq],
    by rintro ⟨x, y⟩ ⟨⟨a, ha, rfl⟩, _⟩; exact ⟨(a, g.symm y), hMP ⟨ha, mem_univ _⟩, by simp⟩⟩

/-- Section normal square functor $\mathfrak{Q}_s$: relations containing $M \times X$ for some
dense $M \subseteq X$. -/
def nsfSection : NormalSquareFunctor.{u} where
  functor X _ := {S | S.Nonempty ∧ ∃ M : Set X, closure M = univ ∧ M ×ˢ univ ⊆ S}
  nonempty {X} _ _ := ⟨univ, ⟨univ_nonempty, univ, closure_univ, subset_univ _⟩⟩
  nonempty_of_mem h := h.1
  map_homeomorph f := nsf_map_homeomorph_eq f (fun _ h ↦ nsfSection_map f h)
    (fun _ h ↦ nsfSection_map f.symm h)
  map_isOpen := fun {_} _ {U} hU ⟨u, hu⟩ ↦ nsf_map_isOpen_eq
    (fun _ h ↦ let ⟨M, hMcl, hMQ⟩ := h.2
      ⟨(h.1.image _).mono subset_union_left, (Subtype.val : U → _) '' M ∪ Uᶜ,
        by have hclU : U ⊆ closure ((Subtype.val : U → _) '' M) := fun x hxU ↦ by
             have hxM : ⟨x, hxU⟩ ∈ closure M := hMcl ▸ mem_univ _
             rwa [hU.isOpenEmbedding_subtypeVal.isInducing.closure_eq_preimage_closure_image]
               at hxM
           exact eq_univ_of_univ_subset ((union_compl_self U).symm ▸
             union_subset (hclU.trans (closure_mono subset_union_left))
               (subset_closure.trans (closure_mono subset_union_right))),
        by rintro ⟨x, y⟩ ⟨⟨u, huM, rfl⟩ | hxn, _⟩
           · by_cases hy : y ∈ U
             · exact Or.inl ⟨(u, ⟨y, hy⟩), hMQ ⟨huM, mem_univ _⟩, rfl⟩
             · exact Or.inr fun hxy ↦ hy hxy.2
           · exact Or.inr fun hxy ↦ hxn hxy.1⟩)
    (fun _ h ↦ by
      obtain ⟨M, hMcl, hMP⟩ := h.2
      obtain ⟨x₀, hx₀U, hx₀M⟩ := mem_closure_iff.mp (hMcl ▸ mem_univ u) U hU hu
      refine ⟨⟨(⟨x₀, hx₀U⟩, ⟨u, hu⟩), mem_diagRestrict_iff.mpr (hMP ⟨hx₀M, mem_univ _⟩)⟩,
        (Subtype.val : U → _) ⁻¹' M, ?_,
        fun ⟨x, y⟩ ⟨hxM, _⟩ ↦ mem_diagRestrict_iff.mpr (hMP ⟨hxM, mem_univ _⟩)⟩
      rw [hU.isOpenEmbedding_subtypeVal.isInducing.closure_eq_preimage_closure_image,
        image_preimage_eq_inter_range, Subtype.range_coe, eq_univ_iff_forall]
      intro x; rw [mem_preimage, mem_closure_iff]; intro W hW hxW
      obtain ⟨z, hzW, hzM⟩ := mem_closure_iff.mp (hMcl ▸ mem_univ x.1) (W ∩ U) (hW.inter hU)
        ⟨hxW, x.2⟩
      exact ⟨z, hzW.1, hzM, hzW.2⟩)
  upward_closed h hSQ := ⟨h.1.mono hSQ, let ⟨M, hM, hMS⟩ := h.2; ⟨M, hM, hMS.trans hSQ⟩⟩
  dense_of_mem {X} _ {_} h := let ⟨M, hM, hMS⟩ := h.2
    eq_univ_of_univ_subset
      ((by rw [closure_prod_eq, hM, closure_univ, univ_prod_univ] :
        closure (M ×ˢ (univ : Set X)) = univ) ▸ closure_mono hMS)

@[simp, grind =] theorem mem_nsfSection_iff {X : Type u} [TopologicalSpace X] {S : Set (X × X)} :
    S ∈ nsfSection.functor X ↔ S.Nonempty ∧ ∃ M : Set X, closure M = univ ∧ M ×ˢ univ ⊆ S := by
  rfl

private lemma nsfAll_map {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (g : A ≃ₜ B) {S : Set (A × A)} (h : S.Nonempty ∧ S = univ) :
    (Prod.map g g '' S).Nonempty ∧ Prod.map g g '' S = univ :=
  ⟨h.1.image _, h.2 ▸ prodMap_homeomorph_univ g⟩

/-- Full-square normal square functor $\mathfrak{Q}_a$: the singleton $\{X \times X\}$ for
nonempty $X$ (and $\emptyset$ for empty $X$). -/
def nsfAll : NormalSquareFunctor.{u} where
  functor X _ := {S | S.Nonempty ∧ S = univ}
  nonempty {X} _ _ := ⟨univ, ⟨univ_nonempty, rfl⟩⟩
  nonempty_of_mem h := h.1
  map_homeomorph f := nsf_map_homeomorph_eq f (fun _ h ↦ nsfAll_map f h)
    (fun _ h ↦ nsfAll_map f.symm h)
  map_isOpen := fun {_} _ {U} _ ⟨u, hu⟩ ↦ nsf_map_isOpen_eq
    (fun _ h ↦ ⟨⟨(u, u), Or.inl ⟨(⟨u, hu⟩, ⟨u, hu⟩), h.2 ▸ mem_univ _, rfl⟩⟩, by
      ext p; simp only [mem_univ, iff_true]; by_cases hp : p ∈ U ×ˢ U
      · exact Or.inl ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩), h.2 ▸ mem_univ _, rfl⟩
      · exact Or.inr hp⟩)
    (fun _ h ↦ ⟨⟨(⟨u, hu⟩, ⟨u, hu⟩), mem_diagRestrict_iff.mpr (h.2 ▸ mem_univ _)⟩,
      by ext; simp [mem_diagRestrict_iff, h.2]⟩)
  upward_closed h hSQ := ⟨h.1.mono hSQ, eq_univ_of_univ_subset (h.2 ▸ hSQ)⟩
  dense_of_mem h := by rw [h.2, closure_univ]

@[simp, grind =] theorem mem_nsfAll_iff {X : Type u} [TopologicalSpace X] {S : Set (X × X)} :
    S ∈ nsfAll.functor X ↔ S.Nonempty ∧ S = univ := by rfl

/-- Local neighborhood characterizations $(L'_d), (L'_v), (L'_h), (L'_s), (L'_a)$. -/
theorem mem_nsfDense_iff_forall_nhds {X : Type u} [TopologicalSpace X] {S : Set (X × X)} :
    S ∈ nsfDense.functor X ↔
      S.Nonempty ∧ ∀ (x : X) (U : Set X), U ∈ 𝓝 x → closure (diagImage S U) = univ := by
  rw [mem_nsfDense_iff]
  refine ⟨fun ⟨hne, hcl⟩ ↦ ⟨hne, fun x U hU ↦ eq_univ_of_univ_subset fun y _ ↦ ?_⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, eq_univ_of_univ_subset fun ⟨x, y⟩ _ ↦ ?_⟩⟩
  · have hy : y ∈ diagSlice (closure S) x := mem_diagSlice_iff.mpr (hcl ▸ mem_univ (x, y))
    rw [diagSlice_closure_eq_biInter_nhds] at hy; exact mem_iInter₂.mp hy U hU
  · rw [← mem_diagSlice_iff, diagSlice_closure_eq_biInter_nhds]
    exact mem_iInter₂.mpr fun U hU ↦ h x U hU ▸ mem_univ y

theorem mem_nsfVert_iff_forall_nhds {X : Type u} [TopologicalSpace X] {S : Set (X × X)} :
    S ∈ nsfVert.functor X ↔
      S.Nonempty ∧ ∀ (x : X) (U : Set X), U ∈ 𝓝 x → closure (diagSlice S x) = univ := by
  rw [mem_nsfVert_iff]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun x _ _ ↦ h x⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun x ↦ h x univ univ_mem⟩⟩

theorem mem_nsfHoriz_iff_forall_nhds {X : Type u} [TopologicalSpace X] {S : Set (X × X)} :
    S ∈ nsfHoriz.functor X ↔
      S.Nonempty ∧ ∀ (x : X) (U : Set X), U ∈ 𝓝 x → diagImage S U = univ := by
  rw [mem_nsfHoriz_iff]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun x U hU ↦ eq_univ_of_univ_subset fun y _ ↦ ?_⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, fun y ↦ eq_univ_iff_forall.mpr fun x ↦ mem_closure_iff_nhds.mpr ?_⟩⟩
  · obtain ⟨z, hzU, hzy⟩ := mem_closure_iff_nhds.mp (h y ▸ mem_univ x) U hU
    exact mem_diagImage_iff.mpr ⟨z, hzU, SetRel.mem_inv.mp (mem_diagSlice_iff.mp hzy)⟩
  · intro U hU; obtain ⟨z, hzU, hzy⟩ := mem_diagImage_iff.mp (h x U hU ▸ mem_univ y)
    exact ⟨z, hzU, mem_diagSlice_iff.mpr (SetRel.mem_inv.mpr hzy)⟩

theorem mem_nsfSection_iff_forall_nhds {X : Type u} [TopologicalSpace X] {S : Set (X × X)} :
    S ∈ nsfSection.functor X ↔
      S.Nonempty ∧ ∀ (x : X) (U : Set X), U ∈ 𝓝 x → ∃ z ∈ U, diagSlice S z = univ := by
  rw [mem_nsfSection_iff]
  refine ⟨fun ⟨hne, M, hM, hMS⟩ ↦ ⟨hne, fun x U hU ↦ ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne, ?_⟩⟩
  · obtain ⟨z, hzU, hzM⟩ := mem_closure_iff_nhds.mp (hM ▸ mem_univ x) U hU
    exact ⟨z, hzU, eq_univ_of_univ_subset fun y _ ↦ mem_diagSlice_iff.mpr (hMS ⟨hzM, mem_univ y⟩)⟩
  · refine ⟨{z : X | diagSlice S z = univ}, eq_univ_iff_forall.mpr fun x ↦
      mem_closure_iff_nhds.mpr fun U hU ↦ h x U hU, ?_⟩
    rintro ⟨z, y⟩ ⟨(hz : diagSlice S z = univ), _⟩
    exact mem_diagSlice_iff.mp (hz ▸ mem_univ y)

theorem mem_nsfAll_iff_forall_nhds {X : Type u} [TopologicalSpace X] {S : Set (X × X)} :
    S ∈ nsfAll.functor X ↔
      S.Nonempty ∧ ∀ (x : X) (U : Set X), U ∈ 𝓝 x → diagSlice S x = univ := by
  rw [mem_nsfAll_iff]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun x _ _ ↦ by ext y; simp [h]⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, eq_univ_iff_forall.mpr fun ⟨x, y⟩ ↦
      mem_diagSlice_iff.mp (h x univ univ_mem ▸ mem_univ y)⟩⟩

/-- Order relations $\mathfrak{Q}_d \preccurlyeq \mathfrak{Q} \preccurlyeq \mathfrak{Q}_a$ and
$\mathfrak{Q}_h \preccurlyeq \mathfrak{Q}_s$. -/
theorem nsfDense_le (𝔔 : NormalSquareFunctor.{u}) : nsfDense ≤ 𝔔 :=
  fun _ _ _ hS ↦ mem_nsfDense_iff.mpr ⟨𝔔.nonempty_of_mem hS, 𝔔.dense_of_mem hS⟩

theorem le_nsfAll (𝔔 : NormalSquareFunctor.{u}) : 𝔔 ≤ nsfAll := by
  intro X _ S hS
  obtain ⟨⟨⟨x₀, _⟩, _⟩, huniv⟩ := mem_nsfAll_iff.mp hS
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨P, hP⟩ := 𝔔.nonempty (X := X)
  exact huniv ▸ 𝔔.upward_closed hP (subset_univ P)

theorem nsfHoriz_le_nsfSection : nsfHoriz.{u} ≤ nsfSection.{u} := by
  intro X _ S hS
  obtain ⟨hne, M, hM, hMS⟩ := mem_nsfSection_iff.mp hS
  refine mem_nsfHoriz_iff.mpr ⟨hne, fun y ↦ eq_univ_iff_forall.mpr fun x ↦
    mem_closure_iff.mpr fun U hU hxU ↦ ?_⟩
  obtain ⟨z, hzU, hzM⟩ := mem_closure_iff.mp (hM ▸ mem_univ x) U hU hxU
  exact ⟨z, hzU, mem_diagSlice_iff.mpr (hMS ⟨hzM, mem_univ y⟩)⟩

private lemma nsfSucc_map {𝔔 : NormalSquareFunctor.{u}} {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (g : A ≃ₜ B) {Q : Set (A × A)}
    (h : ∃ P ∈ semiNbhdDiagSet A, ∃ S ∈ 𝔔.functor A, diagComp P S ⊆ Q) :
    ∃ P ∈ semiNbhdDiagSet B, ∃ S ∈ 𝔔.functor B, diagComp P S ⊆ Prod.map g g '' Q :=
  let ⟨P, hP, S, hS, hPSR⟩ := h
  ⟨_, mem_semiNbhdDiagSet_iff.mpr
    (prodMap_homeomorph_isSemiNbhdDiag g (mem_semiNbhdDiagSet_iff.mp hP)),
  _, by rw [𝔔.map_homeomorph g]; exact ⟨S, hS, rfl⟩,
  prodMap_homeomorph_diagComp g P S ▸ image_mono hPSR⟩

/-- Increment operation $\mathfrak{Q}^+$ on normal square functors: $Q \in \mathfrak{Q}^+(X)$ iff
$P \circ S \subseteq Q$ for some $P \in \mathfrak{S}(X)$ and $S \in \mathfrak{Q}(X)$. -/
def NormalSquareFunctor.succ (𝔔 : NormalSquareFunctor.{u}) : NormalSquareFunctor.{u} where
  functor X _ := {Q | ∃ P ∈ semiNbhdDiagSet X, ∃ S ∈ 𝔔.functor X, diagComp P S ⊆ Q}
  nonempty {X} _ _ := let ⟨S, hS⟩ := 𝔔.nonempty (X := X);
    ⟨univ, ⟨univ, mem_semiNbhdDiagSet_iff.mpr isSemiNbhdDiag_univ, S, hS, subset_univ _⟩⟩
  nonempty_of_mem h := let ⟨P, hP, S, hS, hPSQ⟩ := h; let ⟨⟨x, y⟩, hxy⟩ := 𝔔.nonempty_of_mem hS;
    ⟨(x, y), hPSQ (mem_diagComp_iff.mpr ⟨x, (mem_semiNbhdDiagSet_iff.mp hP).refl x, hxy⟩)⟩
  map_homeomorph f := nsf_map_homeomorph_eq f (fun _ h ↦ nsfSucc_map f h)
    (fun _ h ↦ nsfSucc_map f.symm h)
  map_isOpen {X} _ {U} hU hUne := nsf_map_isOpen_eq
    (fun _ h ↦ by
      obtain ⟨P, hP, S, hS, hPSQ⟩ := h
      obtain ⟨S', hS', hS'U⟩ :=
        mem_diagFamilyRestrict_iff.mp ((Set.ext_iff.mp (𝔔.map_isOpen hU hUne) S).mp hS)
      let P' : Set (X × X) :=
        {p | (∃ hx : p.1 ∈ U, ∃ hy : p.2 ∈ U, (⟨p.1, hx⟩, ⟨p.2, hy⟩) ∈ P) ∨ p.1 ∉ U}
      have hP' : IsSemiNbhdDiag P' := isSemiNbhdDiag_iff_mem_nhds.mpr fun x ↦ by
        by_cases hx : x ∈ U
        · obtain ⟨V, hV, hVP⟩ :=
            mem_comap.mp (nhds_induced Subtype.val ⟨x, hx⟩ ▸
              isSemiNbhdDiag_iff_mem_nhds.mp (mem_semiNbhdDiagSet_iff.mp hP) ⟨x, hx⟩)
          exact Filter.mem_of_superset (inter_mem hV (hU.mem_nhds hx)) fun y ⟨hyV, hyU⟩ ↦
            mem_diagSlice_iff.mpr (Or.inl ⟨hx, hyU, mem_diagSlice_iff.mp (hVP hyV)⟩)
        · convert univ_mem using 1; ext y; simp [P', hx]
      refine ⟨P', mem_semiNbhdDiagSet_iff.mpr hP', S', hS', ?_⟩
      rintro ⟨x, y⟩ hxy; obtain ⟨z, hxzP, hzyS⟩ := mem_diagComp_iff.mp hxy
      by_cases hx : x ∈ U
      · obtain ⟨_, hz, hP'xz⟩ := hxzP.elim id (fun hxn ↦ absurd hx hxn)
        by_cases hy : y ∈ U
        · exact Or.inl ⟨(⟨x, hx⟩, ⟨y, hy⟩), hPSQ (mem_diagComp_iff.mpr ⟨⟨z, hz⟩, hP'xz,
            hS'U ▸ mem_diagRestrict_iff.mpr hzyS⟩), rfl⟩
        · exact Or.inr fun hxy ↦ hy hxy.2
      · exact Or.inr fun hxy ↦ hx hxy.1)
    (fun _ h ↦ let ⟨P, hP, S, hS, hPSR⟩ := h
      ⟨_, mem_semiNbhdDiagSet_iff.mpr ((mem_semiNbhdDiagSet_iff.mp hP).diagRestrict _),
      _, by rw [𝔔.map_isOpen hU hUne]; exact mem_diagFamilyRestrict_iff.mpr ⟨S, hS, rfl⟩,
      (diagRestrict_diagComp_subset P S _).trans (diagRestrict_mono hPSR _)⟩)
  upward_closed h hQR := let ⟨P, hP, S, hS, hPSQ⟩ := h; ⟨P, hP, S, hS, hPSQ.trans hQR⟩
  dense_of_mem h := let ⟨P, hP, S, hS, hPSQ⟩ := h; eq_univ_of_univ_subset (𝔔.dense_of_mem hS ▸
    closure_mono ((subset_diagComp_left (mem_semiNbhdDiagSet_iff.mp hP)).trans hPSQ))

@[simp, grind =] theorem NormalSquareFunctor.mem_succ_functor_iff
    {𝔔 : NormalSquareFunctor.{u}} {X : Type u} [TopologicalSpace X] {Q : Set (X × X)} :
    Q ∈ 𝔔.succ.functor X ↔
      ∃ P ∈ semiNbhdDiagSet X, ∃ S ∈ 𝔔.functor X, diagComp P S ⊆ Q := by rfl

theorem NormalSquareFunctor.succ_mono {𝔔₁ 𝔔₂ : NormalSquareFunctor.{u}} (h : 𝔔₁ ≤ 𝔔₂) :
    𝔔₁.succ ≤ 𝔔₂.succ := fun X _ _ hQ ↦ by
  obtain ⟨P, hP, S, hS, hPSQ⟩ := NormalSquareFunctor.mem_succ_functor_iff.mp hQ
  exact NormalSquareFunctor.mem_succ_functor_iff.mpr ⟨P, hP, S, h X hS, hPSQ⟩

/-- Increment identities $\mathfrak{Q}_v \preccurlyeq \mathfrak{Q}_d^+$ and
$\mathfrak{Q}_a = \mathfrak{Q}_s^+ = \mathfrak{Q}_h^+$. -/
theorem nsfVert_le_nsfDense_succ : nsfVert.{u} ≤ nsfDense.{u}.succ := by
  intro X _ Q hQ
  obtain ⟨P, hP, S, hS, hPSQ⟩ := NormalSquareFunctor.mem_succ_functor_iff.mp hQ
  refine mem_nsfVert_iff.mpr
    ⟨nsfDense.succ.nonempty_of_mem hQ, fun x ↦ eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  have hxint : interior (diagSlice P x) ∈ 𝓝 x :=
    isOpen_interior.mem_nhds (isSemiNbhdDiag_iff.mp (mem_semiNbhdDiagSet_iff.mp hP) x)
  have hd : closure (diagImage S (interior (diagSlice P x))) = univ :=
    (mem_nsfDense_iff_forall_nhds.mp hS).2 x _ hxint
  have hsub : diagImage S (interior (diagSlice P x)) ⊆ diagSlice Q x := by
    rintro z hz; obtain ⟨w, hw, hwz⟩ := mem_diagImage_iff.mp hz
    exact mem_diagSlice_iff.mpr
      (hPSQ (mem_diagComp_iff.mpr ⟨w, mem_diagSlice_iff.mp (interior_subset hw), hwz⟩))
  exact closure_mono hsub (hd ▸ mem_univ y)

theorem nsfHoriz_succ_eq_nsfAll : nsfHoriz.{u}.succ = nsfAll.{u} := by
  refine le_antisymm (le_nsfAll _) ?_
  intro X _ Q hQ
  obtain ⟨P, hP, S, hS, hPSQ⟩ := NormalSquareFunctor.mem_succ_functor_iff.mp hQ
  refine mem_nsfAll_iff.mpr ⟨?_, eq_univ_iff_forall.mpr fun ⟨x, y⟩ ↦ hPSQ ?_⟩
  · obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := nsfHoriz.nonempty_of_mem hS
    exact ⟨(x₀, y₀), hPSQ (mem_diagComp_iff.mpr
      ⟨x₀, (mem_semiNbhdDiagSet_iff.mp hP).refl x₀, hxy₀⟩)⟩
  · have hxint : interior (diagSlice P x) ∈ 𝓝 x :=
      isOpen_interior.mem_nhds (isSemiNbhdDiag_iff.mp (mem_semiNbhdDiagSet_iff.mp hP) x)
    have hh : diagImage S (interior (diagSlice P x)) = univ :=
      (mem_nsfHoriz_iff_forall_nhds.mp hS).2 x _ hxint
    obtain ⟨w, hw, hwy⟩ := mem_diagImage_iff.mp (hh ▸ mem_univ y)
    exact mem_diagComp_iff.mpr ⟨w, mem_diagSlice_iff.mp (interior_subset hw), hwy⟩

theorem nsfSection_succ_eq_nsfAll : nsfSection.{u}.succ = nsfAll.{u} :=
  le_antisymm (le_nsfAll _)
    (nsfHoriz_succ_eq_nsfAll ▸ NormalSquareFunctor.succ_mono nsfHoriz_le_nsfSection)

end NormalSquareFunctors
end TopologicalSpace
