module

public import PaperLib.Combinatorics.GraphMinor.HalinInducedFunction

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Distributive Lattice and Repaired Satz 4 Theory of Induced-Subgraph S-Functions

This module develops the order and lattice structure of induced-subgraph Halin S-functions and
establishes Halin's complete infinite distributivity theorem (Halin 1976, Section 4, Satz 4) on
bounded induced-subgraph S-functions under standard Lean axioms:

1. **Distributive lattice and unboundedness**
   (`SimpleGraph.instDistribLatticeInducedSubgraphSFunction`,
   `SimpleGraph.c4SpikeInducedSFunction`): pointwise order with bottom element
   `SimpleGraph.cliqueNumInducedSFunction`, nonempty greatest lower bounds generated across
   clique-prime induced subgraphs (`SimpleGraph.InducedSubgraphSFunction.sInfOfNonempty`), a
   `DistribLattice` and `OrderBot` structure, and an explicit infinite family taking arbitrarily
   large values on `cycleGraph 4` (`SimpleGraph.not_bddAbove_univ_inducedSubgraphSFunction`).
2. **Bounded induced S-functions and repaired Satz 4 (`SimpleGraph.BoundedInducedSFunction`,
   `SimpleGraph.BoundedInducedSFunction.inf_sSup_and_sup_sInf`,
   `SimpleGraph.instCompleteDistribLatticeBoundedInducedSFunction`)**: induced-subgraph S-functions
   bounded above by `SimpleGraph.bagWidth`, concrete ground producers
   (`SimpleGraph.cliqueNumBoundedSFunction`, `SimpleGraph.HalinSFunction.toBoundedInducedSFunction`,
   `SimpleGraph.hadwigerBoundedSFunction`, `SimpleGraph.bagWidthBoundedSFunction`), the strict
   chain `cliqueNumBoundedSFunction < hadwigerBoundedSFunction < bagWidthBoundedSFunction`, and
   unconditional complete infinite distributivity (`CompleteDistribLattice`).

## References

* R. Halin, "S-functions for graphs", *Journal of Geometry* 8(1–2) (1976), 171–186, Section 4
  (Satz 4).
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  Sections 12.3–12.4.

## Main declarations

* `SimpleGraph.instPartialOrderInducedSubgraphSFunction`,
  `SimpleGraph.cliqueNumInducedSFunction_le`,
  `SimpleGraph.InducedSubgraphSFunction.sInfOfNonempty`,
  `SimpleGraph.InducedSubgraphSFunction.sInfOfNonempty_eval_of_isCliquePrime`,
  `SimpleGraph.InducedSubgraphSFunction.isGLB_sInfOfNonempty`,
  `SimpleGraph.instDistribLatticeInducedSubgraphSFunction`,
  `SimpleGraph.instOrderBotInducedSubgraphSFunction`,
  `SimpleGraph.InducedSubgraphSFunction.sup_eval`,
  `SimpleGraph.InducedSubgraphSFunction.inf_eval_of_isCliquePrime`,
  `SimpleGraph.c4SpikeInducedSFunction`,
  `SimpleGraph.le_eval_c4SpikeInducedSFunction_cycleGraph_four`,
  `SimpleGraph.not_bddAbove_univ_inducedSubgraphSFunction`.
* `SimpleGraph.BoundedInducedSFunction`, `SimpleGraph.BoundedInducedSFunction.eval`,
  `SimpleGraph.cliqueNum_le_bagWidth`, `SimpleGraph.cliqueNumBoundedSFunction`,
  `SimpleGraph.HalinSFunction.toBoundedInducedSFunction`,
  `SimpleGraph.hadwigerBoundedSFunction`, `SimpleGraph.bagWidthBoundedSFunction`,
  `SimpleGraph.cliqueNumBoundedSFunction_lt_hadwigerBoundedSFunction`,
  `SimpleGraph.hadwigerBoundedSFunction_lt_bagWidthBoundedSFunction`.
* `SimpleGraph.instCompleteLatticeBoundedInducedSFunction`,
  `SimpleGraph.BoundedInducedSFunction.sInfOfNonempty`,
  `SimpleGraph.BoundedInducedSFunction.sInf_eq_sInfOfNonempty`,
  `SimpleGraph.BoundedInducedSFunction.sInf_eval_of_nonempty_of_isCliquePrime`,
  `SimpleGraph.BoundedInducedSFunction.inf_eval_of_isCliquePrime`,
  `SimpleGraph.BoundedInducedSFunction.inf_sSup_and_sup_sInf`,
  `SimpleGraph.instCompleteDistribLatticeBoundedInducedSFunction`,
  `SimpleGraph.BoundedInducedSFunction.inf_sSup_eq`,
  `SimpleGraph.BoundedInducedSFunction.sup_sInf_eq`,
  `SimpleGraph.BoundedInducedSFunction.eval_sup_inf_eq`,
  `SimpleGraph.HalinSFunction.toBoundedInducedSFunction_sSup_of_nonempty`.
-/

public section

namespace SimpleGraph

universe u

/-! ### 1. Distributive lattice and unboundedness on `InducedSubgraphSFunction` -/

section InducedDistribLattice

private def isoInduceUniv {V : Type*} (G : SimpleGraph V) : G.induce Set.univ ≃g G where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' := Iff.rfl

private lemma primeSet_nonempty {V : Type*} (G : SimpleGraph V) :
    {U : Set V | IsCliquePrime (G.induce U)}.Nonempty :=
  ⟨∅, isCliquePrime_of_isEmpty (G.induce ∅)⟩

/-- Pointwise partial order on `InducedSubgraphSFunction`. -/
instance instPartialOrderInducedSubgraphSFunction : PartialOrder InducedSubgraphSFunction where
  le f g := ∀ n (G : SimpleGraph (Fin n)), f.onFin n G ≤ g.onFin n G
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ n G := (h₁ n G).trans (h₂ n G)
  le_antisymm _ _ h₁ h₂ := InducedSubgraphSFunction.ext (funext fun n ↦ funext fun G ↦
    le_antisymm (h₁ n G) (h₂ n G))

/-- Definitional expansion of `≤` on `InducedSubgraphSFunction`. -/
lemma InducedSubgraphSFunction.le_def {f g : InducedSubgraphSFunction} :
    (f ≤ g) = ∀ n (G : SimpleGraph (Fin n)), f.onFin n G ≤ g.onFin n G := by
  rfl

/-- Pointwise characterization of `≤` on `InducedSubgraphSFunction` over `SimpleGraph (Fin n)`. -/
theorem InducedSubgraphSFunction.le_iff {f g : InducedSubgraphSFunction} :
    f ≤ g ↔ ∀ n (G : SimpleGraph (Fin n)), f.onFin n G ≤ g.onFin n G := by
  rfl

/-- Monotonicity of `InducedSubgraphSFunction.eval` in the S-function argument. -/
theorem InducedSubgraphSFunction.eval_le_eval {f g : InducedSubgraphSFunction} (h : f ≤ g)
    {V : Type*} [Finite V] (G : SimpleGraph V) : f.eval G ≤ g.eval G := by
  rw [eval_def, eval_def]
  exact h (Nat.card V) (G.map (Finite.equivFin V))

/-- `f ≤ g` holds if and only if `f.eval G ≤ g.eval G` for all finite simple graphs `G`. -/
theorem InducedSubgraphSFunction.le_iff_forall_eval {f g : InducedSubgraphSFunction} :
    f ≤ g ↔ ∀ {V : Type u} [Finite V] (G : SimpleGraph V), f.eval G ≤ g.eval G :=
  ⟨fun h _ _ G ↦ InducedSubgraphSFunction.eval_le_eval h G, fun h _ G ↦ by
    have e : G.comap ULift.down.{u} ≃g G := ⟨Equiv.ulift, Iff.rfl⟩
    simpa [e.eval_inducedSubgraphSFunction_eq] using h (G.comap ULift.down.{u})⟩

/-- `cliqueNumInducedSFunction` is the least `InducedSubgraphSFunction`. -/
theorem cliqueNumInducedSFunction_le (f : InducedSubgraphSFunction) :
    cliqueNumInducedSFunction ≤ f :=
  fun _ G ↦ by simpa using f.cliqueNum_le_eval G

private lemma sInf_image_add_one {A : Set ℕ} (hA : A.Nonempty) :
    sInf ((fun k : ℕ ↦ 1 + k) '' A) = 1 + sInf A := by
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ (Set.mem_image_of_mem _ (Nat.sInf_mem hA))
  · obtain ⟨a, ha, heq⟩ := (Set.mem_image _ _ _).mp (Nat.sInf_mem (hA.image _))
    rw [← heq]
    exact Nat.add_le_add_left (csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ha) 1

/-- Greatest lower bound of any nonempty set `s` of `InducedSubgraphSFunction`s, generated via
`ofPrimeKernel` from the pointwise infimum kernel `P ↦ sInf ((fun b ↦ b.eval P) '' s)`. -/
noncomputable def InducedSubgraphSFunction.sInfOfNonempty {s : Set InducedSubgraphSFunction}
    (hs : s.Nonempty) : InducedSubgraphSFunction :=
  InducedSubgraphSFunction.ofPrimeKernel
    (@fun _ _ P ↦ sInf ((fun b : InducedSubgraphSFunction ↦ b.eval P) '' s))
    (fun P ↦ by
      obtain ⟨b₀, hb₀⟩ := hs
      exact Nat.eq_zero_of_le_zero
        ((csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ (Set.mem_image_of_mem _ hb₀)).trans_eq
          (b₀.eval_of_isEmpty P)))
    (fun e ↦ congrArg sInf (by
      ext k
      simp [e.eval_inducedSubgraphSFunction_eq]))
    (fun P ↦ by
      have himg : (fun b : InducedSubgraphSFunction ↦ b.eval (P.join (completeGraph (Fin 1)))) ''
          s = (fun k : ℕ ↦ 1 + k) '' ((fun b : InducedSubgraphSFunction ↦ b.eval P) '' s) := by
        ext k
        simp [InducedSubgraphSFunction.eval_apex]
      rw [himg, sInf_image_add_one (Set.Nonempty.image _ hs)])

private lemma sInfOfNonempty_eval_eq {s : Set InducedSubgraphSFunction} (hs : s.Nonempty)
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    (InducedSubgraphSFunction.sInfOfNonempty hs).eval G =
      sSup ((fun U : Set V ↦
        sInf ((fun b : InducedSubgraphSFunction ↦ b.eval (G.induce U)) '' s)) ''
        {U : Set V | IsCliquePrime (G.induce U)}) := by
  rw [InducedSubgraphSFunction.sInfOfNonempty, InducedSubgraphSFunction.ofPrimeKernel_eval]
  refine congrArg sSup ?_
  ext k
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U, hU, congrArg sInf (by
      ext m
      simp [(Iso.map (Finite.equivFin U) (G.induce U)).eval_inducedSubgraphSFunction_eq])⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U, hU, congrArg sInf (by
      ext m
      simp [(Iso.map (Finite.equivFin U) (G.induce U)).eval_inducedSubgraphSFunction_eq])⟩

/-- On any clique-prime finite simple graph `P`, `InducedSubgraphSFunction.sInfOfNonempty hs`
evaluates directly to the pointwise infimum `sInf ((fun b ↦ b.eval P) '' s)`. -/
theorem InducedSubgraphSFunction.sInfOfNonempty_eval_of_isCliquePrime
    {s : Set InducedSubgraphSFunction} (hs : s.Nonempty) {V : Type*} [Finite V]
    {P : SimpleGraph V} (hP : IsCliquePrime P) :
    (sInfOfNonempty hs).eval P = sInf ((fun b : InducedSubgraphSFunction ↦ b.eval P) '' s) := by
  rw [sInfOfNonempty_eval_eq]
  refine le_antisymm (csSup_le ((primeSet_nonempty P).image _) ?_) ?_
  · rintro _ ⟨U, _, rfl⟩
    dsimp only
    obtain ⟨b₀, hb₀s, hb₀_eq⟩ :=
      (Set.mem_image _ _ _).mp
        (Nat.sInf_mem (Set.Nonempty.image (fun b : InducedSubgraphSFunction ↦ b.eval P) hs))
    rw [← hb₀_eq]
    exact (csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ (Set.mem_image_of_mem _ hb₀s)).trans
      (b₀.eval_mono_embedding (Embedding.induce U))
  · have huniv : IsCliquePrime (P.induce Set.univ) :=
      (isoInduceUniv P).isCliquePrime_iff.mpr hP
    have hval : sInf ((fun b : InducedSubgraphSFunction ↦ b.eval P) '' s) =
        sInf ((fun b : InducedSubgraphSFunction ↦ b.eval (P.induce Set.univ)) '' s) :=
      congrArg sInf (by
        ext k
        simp [(isoInduceUniv P).eval_inducedSubgraphSFunction_eq])
    rw [hval]
    exact le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem _ huniv)

/-- `InducedSubgraphSFunction.sInfOfNonempty hs` is the greatest lower bound of `s` in
`InducedSubgraphSFunction`. -/
theorem InducedSubgraphSFunction.isGLB_sInfOfNonempty {s : Set InducedSubgraphSFunction}
    (hs : s.Nonempty) : IsGLB s (InducedSubgraphSFunction.sInfOfNonempty hs) := by
  refine ⟨fun b hbs n G ↦ ?_, fun l hl n G ↦ ?_⟩
  · rw [← (sInfOfNonempty hs).eval_fin G, ← b.eval_fin G, sInfOfNonempty_eval_eq]
    refine csSup_le ((primeSet_nonempty G).image _) ?_
    rintro _ ⟨U, _, rfl⟩
    exact (csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ (Set.mem_image_of_mem _ hbs)).trans
      (b.eval_mono_embedding (Embedding.induce U))
  · obtain ⟨U, hU, hU_eq⟩ := l.exists_isCliquePrime_induce_eval_eq G
    rw [← l.eval_fin G, ← (sInfOfNonempty hs).eval_fin G, ← hU_eq, sInfOfNonempty_eval_eq]
    have hle_inf : l.eval (G.induce U) ≤
        sInf ((fun b : InducedSubgraphSFunction ↦ b.eval (G.induce U)) '' s) := by
      refine le_csInf (Set.Nonempty.image _ hs) ?_
      rintro _ ⟨b, hbs, rfl⟩
      exact InducedSubgraphSFunction.eval_le_eval (hl hbs) (G.induce U)
    exact hle_inf.trans (le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem _ hU))

/-- Distributive lattice structure on `InducedSubgraphSFunction`: binary joins evaluate as
pointwise `max`, and binary meets evaluate via `sInfOfNonempty` across clique-prime induced
subgraphs. -/
noncomputable instance instDistribLatticeInducedSubgraphSFunction :
    DistribLattice InducedSubgraphSFunction where
  sup f g :=
    { onFin n G := max (f.onFin n G) (g.onFin n G)
      onFin_zero G := by simp [f.onFin_zero G, g.onFin_zero G]
      mono_embedding h := max_le_max (f.mono_embedding h) (g.mono_embedding h)
      onFin_apex {_} G {_} e := by
        rw [f.onFin_apex G e, g.onFin_apex G e]
        omega
      onFin_cliqueSum {_ _ _ _ _ _} g₁ g₂ {_} e := by
        rw [f.onFin_cliqueSum g₁ g₂ e, g.onFin_cliqueSum g₁ g₂ e]
        omega }
  le_sup_left _ _ _ _ := le_max_left _ _
  le_sup_right _ _ _ _ := le_max_right _ _
  sup_le _ _ _ h₁ h₂ n G := max_le (h₁ n G) (h₂ n G)
  inf f g := InducedSubgraphSFunction.sInfOfNonempty (Set.insert_nonempty f {g})
  inf_le_left f g :=
    (InducedSubgraphSFunction.isGLB_sInfOfNonempty (Set.insert_nonempty f {g})).1
      (Set.mem_insert f {g})
  inf_le_right f g :=
    (InducedSubgraphSFunction.isGLB_sInfOfNonempty (Set.insert_nonempty f {g})).1
      (Set.mem_insert_of_mem f rfl)
  le_inf _ f g h₁ h₂ :=
    (InducedSubgraphSFunction.isGLB_sInfOfNonempty (Set.insert_nonempty f {g})).2
      (by
        rintro b (rfl | rfl)
        · exact h₁
        · exact h₂)
  le_sup_inf x y z n G := by
    let xy : InducedSubgraphSFunction :=
      { onFin m H := max (x.onFin m H) (y.onFin m H)
        onFin_zero H := by simp [x.onFin_zero H, y.onFin_zero H]
        mono_embedding h := max_le_max (x.mono_embedding h) (y.mono_embedding h)
        onFin_apex {_} H {_} e := by
          rw [x.onFin_apex H e, y.onFin_apex H e]
          omega
        onFin_cliqueSum {_ _ _ _ _ _} g₁ g₂ {_} e := by
          rw [x.onFin_cliqueSum g₁ g₂ e, y.onFin_cliqueSum g₁ g₂ e]
          omega }
    let xz : InducedSubgraphSFunction :=
      { onFin m H := max (x.onFin m H) (z.onFin m H)
        onFin_zero H := by simp [x.onFin_zero H, z.onFin_zero H]
        mono_embedding h := max_le_max (x.mono_embedding h) (z.mono_embedding h)
        onFin_apex {_} H {_} e := by
          rw [x.onFin_apex H e, z.onFin_apex H e]
          omega
        onFin_cliqueSum {_ _ _ _ _ _} g₁ g₂ {_} e := by
          rw [x.onFin_cliqueSum g₁ g₂ e, z.onFin_cliqueSum g₁ g₂ e]
          omega }
    change (InducedSubgraphSFunction.sInfOfNonempty (Set.insert_nonempty xy {xz})).onFin n G ≤
      max (x.onFin n G)
        ((InducedSubgraphSFunction.sInfOfNonempty (Set.insert_nonempty y {z})).onFin n G)
    rw [← InducedSubgraphSFunction.eval_fin, sInfOfNonempty_eval_eq]
    refine csSup_le ((primeSet_nonempty G).image _) ?_
    rintro _ ⟨U, hU, rfl⟩
    dsimp only
    set P := G.induce U
    have hpair₁ : sInf ((fun b : InducedSubgraphSFunction ↦ b.eval P) '' {xy, xz}) =
        min (max (x.eval P) (y.eval P)) (max (x.eval P) (z.eval P)) := by
      have himg : (fun b : InducedSubgraphSFunction ↦ b.eval P) ''
          ({xy, xz} : Set InducedSubgraphSFunction) =
          {max (x.eval P) (y.eval P), max (x.eval P) (z.eval P)} := by
        ext k
        simp [InducedSubgraphSFunction.eval_def, xy, xz]
      rw [himg, csInf_pair]
    have hpair₂ : min (y.eval P) (z.eval P) =
        sInf ((fun b : InducedSubgraphSFunction ↦ b.eval P) '' {y, z}) := by
      have himg : (fun b : InducedSubgraphSFunction ↦ b.eval P) ''
          ({y, z} : Set InducedSubgraphSFunction) = {y.eval P, z.eval P} := by
        ext k
        simp
      rw [himg, csInf_pair]
    have hxP : x.eval P ≤ x.onFin n G :=
      (x.eval_mono_embedding (Embedding.induce U)).trans_eq (x.eval_fin G)
    have hyzP : min (y.eval P) (z.eval P) ≤
        (InducedSubgraphSFunction.sInfOfNonempty (Set.insert_nonempty y {z})).onFin n G := by
      rw [← InducedSubgraphSFunction.eval_fin, sInfOfNonempty_eval_eq, hpair₂]
      exact le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem _ hU)
    rw [hpair₁]
    omega

/-- `cliqueNumInducedSFunction` is the bottom element `⊥` of `InducedSubgraphSFunction`. -/
noncomputable instance instOrderBotInducedSubgraphSFunction :
    OrderBot InducedSubgraphSFunction where
  bot := cliqueNumInducedSFunction
  bot_le := cliqueNumInducedSFunction_le

@[simp]
theorem InducedSubgraphSFunction.bot_eq_cliqueNumInducedSFunction :
    (⊥ : InducedSubgraphSFunction) = cliqueNumInducedSFunction := by
  rfl

/-- Binary join `f ⊔ g` on `InducedSubgraphSFunction` evaluates as pointwise `max`. -/
@[simp]
theorem InducedSubgraphSFunction.sup_eval (f g : InducedSubgraphSFunction)
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    (f ⊔ g).eval G = max (f.eval G) (g.eval G) := by
  rw [eval_def, eval_def, eval_def]
  rfl

/-- On any clique-prime finite simple graph `P`, the binary meet `f ⊓ g` of two
`InducedSubgraphSFunction`s evaluates directly to `min (f.eval P) (g.eval P)`. -/
theorem InducedSubgraphSFunction.inf_eval_of_isCliquePrime (f g : InducedSubgraphSFunction)
    {V : Type*} [Finite V] {P : SimpleGraph V} (hP : IsCliquePrime P) :
    (f ⊓ g).eval P = min (f.eval P) (g.eval P) := by
  have hinf : f ⊓ g = sInfOfNonempty (Set.insert_nonempty f {g}) := rfl
  rw [hinf, sInfOfNonempty_eval_of_isCliquePrime _ hP]
  have himg : (fun b : InducedSubgraphSFunction ↦ b.eval P) ''
      ({f, g} : Set InducedSubgraphSFunction) = {f.eval P, g.eval P} := by
    ext k
    simp
  rw [himg, csInf_pair]

private def univVerts {W : Type*} (H : SimpleGraph W) : Set W :=
  {w : W | ∀ u : W, u ≠ w → H.Adj w u}

private noncomputable def rawC4Kernel (M : ℕ) {W : Type*} (H : SimpleGraph W) : ℕ :=
  @ite ℕ (Nonempty (cycleGraph 4 ↪g H))
    (Classical.propDecidable (Nonempty (cycleGraph 4 ↪g H)))
    (M + Nat.card (univVerts H)) H.cliqueNum

private lemma nonempty_c4_emb_join_fin1_iff {W : Type*} {P : SimpleGraph W} :
    Nonempty (cycleGraph 4 ↪g P.join (completeGraph (Fin 1))) ↔
      Nonempty (cycleGraph 4 ↪g P) := by
  have hne_all : ∀ k : Fin 4, k + 2 ≠ k := by decide
  have hnadj_all : ∀ k : Fin 4, ¬ (cycleGraph 4).Adj k (k + 2) := by decide
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨ψ⟩ ↦ ⟨(Embedding.joinInl).comp ψ⟩⟩
  have hall : ∀ i : Fin 4, ∃ w : W, φ i = Sum.inl w := by
    intro i
    rcases hi : φ i with w | z
    · exact ⟨w, rfl⟩
    · rcases hj : φ (i + 2) with u | z'
      · have hadj : (P.join (completeGraph (Fin 1))).Adj (φ i) (φ (i + 2)) := by
          rw [hi, hj]
          exact join_adj_inr_inl z u
        exact (hnadj_all i (φ.map_adj_iff.mp hadj)).elim
      · exact (hne_all i (φ.injective (by rw [hj, hi, Subsingleton.elim z' z]))).elim
  let fW : Fin 4 → W := fun i ↦ (hall i).choose
  have hfW : ∀ i : Fin 4, Sum.inl (fW i) = φ i := fun i ↦ (hall i).choose_spec.symm
  refine ⟨{ toFun := fW, inj' := ?_, map_rel_iff' := ?_ }⟩
  · intro i j hij
    exact φ.injective (by rw [← hfW i, ← hfW j, hij])
  · intro i j
    change P.Adj (fW i) (fW j) ↔ (cycleGraph 4).Adj i j
    rw [← join_adj_inl (H := completeGraph (Fin 1)), hfW i, hfW j, φ.map_adj_iff]

private lemma natCard_univVerts_join_fin1 {W : Type*} [Finite W] (P : SimpleGraph W) :
    Nat.card (univVerts (P.join (completeGraph (Fin 1)))) = 1 + Nat.card (univVerts P) := by
  have eqv : univVerts P ⊕ Fin 1 ≃ univVerts (P.join (completeGraph (Fin 1))) :=
    { toFun := fun
        | .inl w => ⟨.inl w.1, fun
            | .inl u, hne => join_adj_inl.mpr (w.2 u fun h ↦ hne (congrArg Sum.inl h))
            | .inr z, _ => join_adj_inl_inr w.1 z⟩
        | .inr z => ⟨.inr z, fun
            | .inl u, _ => join_adj_inr_inl z u
            | .inr z', hne => (hne (congrArg Sum.inr (Subsingleton.elim z' z))).elim⟩
      invFun := fun ⟨x, hx⟩ ↦
        match x, hx with
        | .inl w, hw => .inl ⟨w, fun u hu ↦
            join_adj_inl.mp (hw (.inl u) (Sum.inl_injective.ne hu))⟩
        | .inr z, _ => .inr z
      left_inv := fun
        | .inl _ => rfl
        | .inr _ => rfl
      right_inv := fun
        | ⟨.inl _, _⟩ => rfl
        | ⟨.inr _, _⟩ => rfl }
  rw [← Nat.card_congr eqv, Nat.card_sum, Nat.card_eq_fintype_card (α := Fin 1), Fintype.card_fin,
    Nat.add_comm]

/-- Family of concrete `InducedSubgraphSFunction`s indexed by `M : ℕ` that evaluate `cycleGraph 4`
to at least `M`, witnessing that induced-subgraph S-functions admit no universal upper bound. -/
noncomputable def c4SpikeInducedSFunction (M : ℕ) : InducedSubgraphSFunction :=
  InducedSubgraphSFunction.ofPrimeKernel (@fun _ _ H ↦ rawC4Kernel M H)
    (fun P ↦ by
      classical
      have hnot : ¬ Nonempty (cycleGraph 4 ↪g P) := fun ⟨φ⟩ ↦ isEmptyElim (φ 0)
      simp [rawC4Kernel, hnot])
    (fun {W V} _ _ {P Q} e ↦ by
      classical
      have hemb : Nonempty (cycleGraph 4 ↪g P) ↔ Nonempty (cycleGraph 4 ↪g Q) :=
        ⟨fun ⟨φ⟩ ↦ ⟨e.toEmbedding.comp φ⟩, fun ⟨ψ⟩ ↦ ⟨e.symm.toEmbedding.comp ψ⟩⟩
      have hcard : Nat.card (univVerts P) = Nat.card (univVerts Q) := by
        refine Nat.card_congr
          { toFun := fun w ↦ ⟨e w.1, fun v hv ↦ ?_⟩
            invFun := fun v ↦ ⟨e.symm v.1, fun w hw ↦ ?_⟩
            left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.1)
            right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1) }
        · have hne : e.symm v ≠ w.1 :=
            fun h ↦ hv ((congrArg e h).symm.trans (e.apply_symm_apply v)).symm
          simpa using e.map_adj_iff.mpr (w.2 (e.symm v) hne)
        · have hne : e w ≠ v.1 :=
            fun h ↦ hw ((congrArg e.symm h).symm.trans (e.symm_apply_apply w)).symm
          simpa using e.symm.map_adj_iff.mpr (v.2 (e w) hne)
      by_cases h : Nonempty (cycleGraph 4 ↪g P)
      · have hQ : Nonempty (cycleGraph 4 ↪g Q) := hemb.mp h
        simp [rawC4Kernel, h, hQ, hcard]
      · have hQ : ¬ Nonempty (cycleGraph 4 ↪g Q) := h ∘ hemb.mpr
        simp [rawC4Kernel, h, hQ, cliqueNum_congr e])
    (fun P ↦ by
      classical
      by_cases h : Nonempty (cycleGraph 4 ↪g P)
      · have hJ : Nonempty (cycleGraph 4 ↪g P.join (completeGraph (Fin 1))) :=
          nonempty_c4_emb_join_fin1_iff.mpr h
        simp only [rawC4Kernel, hJ, h, ↓reduceIte, natCard_univVerts_join_fin1]
        omega
      · have hJ : ¬ Nonempty (cycleGraph 4 ↪g P.join (completeGraph (Fin 1))) :=
          h ∘ nonempty_c4_emb_join_fin1_iff.mp
        simp [rawC4Kernel, hJ, h, cliqueNum_apex])

/-- `c4SpikeInducedSFunction M` evaluates `cycleGraph 4` to at least `M`. -/
theorem le_eval_c4SpikeInducedSFunction_cycleGraph_four (M : ℕ) :
    M ≤ (c4SpikeInducedSFunction M).eval (cycleGraph 4) := by
  classical
  rw [c4SpikeInducedSFunction, InducedSubgraphSFunction.ofPrimeKernel_eval]
  have huniv : IsCliquePrime ((cycleGraph 4).induce Set.univ) :=
    (isoInduceUniv (cycleGraph 4)).isCliquePrime_iff.mpr isCliquePrime_cycleGraph_four
  have e4 : cycleGraph 4 ≃g
      ((cycleGraph 4).induce Set.univ).map (Finite.equivFin ↑(Set.univ : Set (Fin 4))) :=
    (isoInduceUniv (cycleGraph 4)).symm.trans (Iso.map _ _)
  have hc4 : Nonempty (cycleGraph 4 ↪g
      ((cycleGraph 4).induce Set.univ).map (Finite.equivFin ↑(Set.univ : Set (Fin 4)))) :=
    ⟨e4.toEmbedding⟩
  have hraw : M ≤ rawC4Kernel M
      (((cycleGraph 4).induce Set.univ).map (Finite.equivFin ↑(Set.univ : Set (Fin 4)))) := by
    simp only [rawC4Kernel, hc4, ↓reduceIte]
    omega
  exact hraw.trans (le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem _ huniv))

/-- The full type `InducedSubgraphSFunction` admits no upper bound under pointwise order, because
`cycleGraph 4` can be assigned arbitrarily large natural values. -/
theorem not_bddAbove_univ_inducedSubgraphSFunction :
    ¬ BddAbove (Set.univ : Set InducedSubgraphSFunction) := by
  rintro ⟨T, hT⟩
  have hle : T.eval (cycleGraph 4) + 1 ≤
      (c4SpikeInducedSFunction (T.eval (cycleGraph 4) + 1)).eval (cycleGraph 4) :=
    le_eval_c4SpikeInducedSFunction_cycleGraph_four _
  have hub : (c4SpikeInducedSFunction (T.eval (cycleGraph 4) + 1)).eval (cycleGraph 4) ≤
      T.eval (cycleGraph 4) :=
    InducedSubgraphSFunction.eval_le_eval (hT (Set.mem_univ _)) (cycleGraph 4)
  omega

end InducedDistribLattice

/-! ### 2. Bounded induced S-functions, order embedding from `HalinSFunction`, and Satz 4 -/

section BoundedCompleteDistribLattice

/-- A **bounded induced-subgraph Halin S-function**: an `InducedSubgraphSFunction` bounded above by
`SimpleGraph.bagWidth` on all finite simple graphs. -/
structure BoundedInducedSFunction : Type extends InducedSubgraphSFunction where
  /-- Universal upper bound by bag-width (`treewidth + 1` on nonempty graphs, `0` on empty). -/
  onFin_le_bagWidth : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), onFin n G ≤ G.bagWidth

@[ext]
theorem BoundedInducedSFunction.ext {f g : BoundedInducedSFunction}
    (h : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), f.onFin n G = g.onFin n G) : f = g := by
  cases f
  cases g
  congr
  exact InducedSubgraphSFunction.ext (funext fun n ↦ funext fun G ↦ h n G)

/-- Universe-polymorphic evaluation of a `BoundedInducedSFunction` on any finite simple graph. -/
noncomputable def BoundedInducedSFunction.eval {V : Type*} [Finite V]
    (f : BoundedInducedSFunction) (G : SimpleGraph V) : ℕ :=
  f.toInducedSubgraphSFunction.eval G

/-- Definitional expansion of `SimpleGraph.BoundedInducedSFunction.eval`. -/
lemma BoundedInducedSFunction.eval_def {V : Type*} [Finite V] (f : BoundedInducedSFunction)
    (G : SimpleGraph V) : f.eval G = f.toInducedSubgraphSFunction.eval G := by
  rfl

@[simp]
theorem BoundedInducedSFunction.eval_fin (f : BoundedInducedSFunction) {n : ℕ}
    (G : SimpleGraph (Fin n)) : f.eval G = f.onFin n G :=
  f.toInducedSubgraphSFunction.eval_fin G

/-- Every `BoundedInducedSFunction` is bounded above by `G.bagWidth` across all finite simple
graphs. -/
theorem BoundedInducedSFunction.eval_le_bagWidth (f : BoundedInducedSFunction)
    {V : Type*} [Finite V] (G : SimpleGraph V) : f.eval G ≤ G.bagWidth := by
  rw [eval_def, InducedSubgraphSFunction.eval_def]
  exact (f.onFin_le_bagWidth _ _).trans_eq (Iso.map (Finite.equivFin V) G).symm.bagWidth_eq

/-- On every finite simple graph `G`, the clique number is bounded above by `G.bagWidth`. -/
theorem cliqueNum_le_bagWidth {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.cliqueNum ≤ G.bagWidth := by
  by_cases hV : Nonempty V
  · rw [bagWidth_of_nonempty]
    exact G.cliqueNum_le_treewidth_add_one
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [G.cliqueNum_of_isEmpty, bagWidth_of_isEmpty]

/-- The **clique number** $\omega(G)$, bundled as a `BoundedInducedSFunction`. -/
noncomputable def cliqueNumBoundedSFunction : BoundedInducedSFunction where
  toInducedSubgraphSFunction := cliqueNumInducedSFunction
  onFin_le_bagWidth n G :=
    (cliqueNumInducedSFunction_onFin n G).trans_le (cliqueNum_le_bagWidth G)

@[simp]
theorem cliqueNumBoundedSFunction_onFin (n : ℕ) (G : SimpleGraph (Fin n)) :
    cliqueNumBoundedSFunction.onFin n G = G.cliqueNum :=
  cliqueNumInducedSFunction_onFin n G

@[simp]
theorem cliqueNumBoundedSFunction_eval {V : Type*} [Finite V] (G : SimpleGraph V) :
    cliqueNumBoundedSFunction.eval G = G.cliqueNum := by
  rw [BoundedInducedSFunction.eval_def]
  exact cliqueNumInducedSFunction_eval G

/-- Pointwise partial order on `BoundedInducedSFunction`. -/
instance instPartialOrderBoundedInducedSFunction : PartialOrder BoundedInducedSFunction where
  le f g := ∀ n (G : SimpleGraph (Fin n)), f.onFin n G ≤ g.onFin n G
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ n G := (h₁ n G).trans (h₂ n G)
  le_antisymm _ _ h₁ h₂ := BoundedInducedSFunction.ext fun n G ↦ le_antisymm (h₁ n G) (h₂ n G)

/-- Definitional expansion of `≤` on `BoundedInducedSFunction`. -/
lemma BoundedInducedSFunction.le_def {f g : BoundedInducedSFunction} :
    (f ≤ g) = ∀ n (G : SimpleGraph (Fin n)), f.onFin n G ≤ g.onFin n G := by
  rfl

/-- Pointwise characterization of `≤` on `BoundedInducedSFunction`. -/
theorem BoundedInducedSFunction.le_iff {f g : BoundedInducedSFunction} :
    f ≤ g ↔ ∀ n (G : SimpleGraph (Fin n)), f.onFin n G ≤ g.onFin n G := by
  rfl

/-- Monotonicity of `BoundedInducedSFunction.eval` in the S-function argument. -/
theorem BoundedInducedSFunction.eval_le_eval {f g : BoundedInducedSFunction} (h : f ≤ g)
    {V : Type*} [Finite V] (G : SimpleGraph V) : f.eval G ≤ g.eval G := by
  rw [eval_def, eval_def]
  exact InducedSubgraphSFunction.eval_le_eval h G

/-- Canonical order-embedding from minor-monotone `HalinSFunction`s into
`BoundedInducedSFunction`s. -/
def HalinSFunction.toBoundedInducedSFunction : HalinSFunction ↪o BoundedInducedSFunction where
  toFun f :=
    { toInducedSubgraphSFunction := f.toInducedSubgraphSFunction
      onFin_le_bagWidth := fun _ G ↦ by simpa using eval_le_bagWidth f G }
  inj' f g h := HalinSFunction.ext (funext fun n ↦ funext fun G ↦ by
    have hG := congrArg (fun b : BoundedInducedSFunction ↦ b.onFin n G) h
    simpa [HalinSFunction.toInducedSubgraphSFunction_onFin] using hG)
  map_rel_iff' {a b} := by
    change (∀ n (G : SimpleGraph (Fin n)),
        a.toInducedSubgraphSFunction.onFin n G ≤ b.toInducedSubgraphSFunction.onFin n G) ↔
      ∀ n (G : SimpleGraph (Fin n)), a.onFin n G ≤ b.onFin n G
    simp only [HalinSFunction.toInducedSubgraphSFunction_onFin]

@[simp]
theorem HalinSFunction.toBoundedInducedSFunction_onFin (f : HalinSFunction) (n : ℕ)
    (G : SimpleGraph (Fin n)) :
    (HalinSFunction.toBoundedInducedSFunction f).onFin n G = f.onFin n G := by
  change f.toInducedSubgraphSFunction.onFin n G = f.onFin n G
  exact f.toInducedSubgraphSFunction_onFin n G

@[simp]
theorem HalinSFunction.toBoundedInducedSFunction_eval (f : HalinSFunction)
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    (HalinSFunction.toBoundedInducedSFunction f).eval G = f.eval G := by
  rw [BoundedInducedSFunction.eval_def]
  exact f.toInducedSubgraphSFunction_eval G

/-- The **Hadwiger number** $\eta(G)$, bundled as a `BoundedInducedSFunction`. -/
noncomputable def hadwigerBoundedSFunction : BoundedInducedSFunction :=
  HalinSFunction.toBoundedInducedSFunction hadwigerSFunction

@[simp]
theorem hadwigerBoundedSFunction_onFin (n : ℕ) (G : SimpleGraph (Fin n)) :
    hadwigerBoundedSFunction.onFin n G = G.hadwigerNum := by
  rw [hadwigerBoundedSFunction, HalinSFunction.toBoundedInducedSFunction_onFin,
    hadwigerSFunction_onFin]

@[simp]
theorem hadwigerBoundedSFunction_eval {V : Type*} [Finite V] (G : SimpleGraph V) :
    hadwigerBoundedSFunction.eval G = G.hadwigerNum := by
  rw [hadwigerBoundedSFunction, HalinSFunction.toBoundedInducedSFunction_eval,
    hadwigerSFunction_eval]

/-- The **bag-width** $\Delta(G)$, bundled as a `BoundedInducedSFunction`. -/
noncomputable def bagWidthBoundedSFunction : BoundedInducedSFunction :=
  HalinSFunction.toBoundedInducedSFunction treewidthSFunction

@[simp]
theorem bagWidthBoundedSFunction_onFin (n : ℕ) (G : SimpleGraph (Fin n)) :
    bagWidthBoundedSFunction.onFin n G = G.bagWidth := by
  rw [bagWidthBoundedSFunction, HalinSFunction.toBoundedInducedSFunction_onFin,
    treewidthSFunction_onFin]

@[simp]
theorem bagWidthBoundedSFunction_eval {V : Type*} [Finite V] (G : SimpleGraph V) :
    bagWidthBoundedSFunction.eval G = G.bagWidth := by
  rw [bagWidthBoundedSFunction, HalinSFunction.toBoundedInducedSFunction_eval,
    treewidthSFunction_eval]

/-- `cliqueNumBoundedSFunction` is the least `BoundedInducedSFunction`. -/
theorem cliqueNumBoundedSFunction_le (f : BoundedInducedSFunction) :
    cliqueNumBoundedSFunction ≤ f :=
  cliqueNumInducedSFunction_le f.toInducedSubgraphSFunction

/-- `bagWidthBoundedSFunction` is the greatest `BoundedInducedSFunction`. -/
theorem le_bagWidthBoundedSFunction (f : BoundedInducedSFunction) :
    f ≤ bagWidthBoundedSFunction :=
  fun n G ↦ (f.onFin_le_bagWidth n G).trans_eq (bagWidthBoundedSFunction_onFin n G).symm

/-- Strict separation `cliqueNumBoundedSFunction < hadwigerBoundedSFunction`, witnessed on
`cycleGraph 4` ($\omega(C_4) = 2 < 3 = \eta(C_4)$). -/
theorem cliqueNumBoundedSFunction_lt_hadwigerBoundedSFunction :
    cliqueNumBoundedSFunction < hadwigerBoundedSFunction := by
  refine lt_of_le_of_ne (cliqueNumBoundedSFunction_le hadwigerBoundedSFunction) fun heq ↦ ?_
  have h := congrArg (fun f : BoundedInducedSFunction ↦ f.eval (cycleGraph 4)) heq
  rw [cliqueNumBoundedSFunction_eval, hadwigerBoundedSFunction_eval,
    ← hadwigerSFunction_eval, hadwigerSFunction.eval_cycleGraph_four] at h
  have hlt := cliqueNum_not_minor_monotone_cycleGraph_four.2
  have hc3 : (completeGraph (Fin 3)).cliqueNum = 3 := by simp [cliqueNum_top]
  omega

/-- Strict separation `hadwigerBoundedSFunction < bagWidthBoundedSFunction`, witnessed on the
octahedron graph $C_4 \star \overline{K}_2$ ($\eta = 4 < 5 = \Delta$). -/
theorem hadwigerBoundedSFunction_lt_bagWidthBoundedSFunction :
    hadwigerBoundedSFunction < bagWidthBoundedSFunction :=
  HalinSFunction.toBoundedInducedSFunction.lt_iff_lt.mpr hadwigerSFunction_lt_treewidthSFunction

private lemma bddAbove_image_bounded_onFin (s : Set BoundedInducedSFunction) (n : ℕ)
    (G : SimpleGraph (Fin n)) :
    BddAbove ((fun f : BoundedInducedSFunction ↦ f.onFin n G) '' s) := by
  refine ⟨G.bagWidth, ?_⟩
  rintro _ ⟨f, _, rfl⟩
  exact f.onFin_le_bagWidth n G

private lemma exists_mem_eq_sSup_bounded_onFin {s : Set BoundedInducedSFunction} (hs : s.Nonempty)
    (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ f ∈ s, f.onFin n G = sSup ((fun g : BoundedInducedSFunction ↦ g.onFin n G) '' s) :=
  (Set.mem_image _ _ _).mp
    (Nat.sSup_mem (Set.Nonempty.image _ hs) (bddAbove_image_bounded_onFin s n G))

/-- Pointwise supremum of a nonempty set of `BoundedInducedSFunction`s. -/
noncomputable def BoundedInducedSFunction.sSupOfNonempty {s : Set BoundedInducedSFunction}
    (hs : s.Nonempty) : BoundedInducedSFunction where
  onFin n G := sSup ((fun f : BoundedInducedSFunction ↦ f.onFin n G) '' s)
  onFin_zero G := by
    obtain ⟨f, _, hf⟩ := exists_mem_eq_sSup_bounded_onFin hs 0 G
    rw [← hf, f.onFin_zero]
  mono_embedding {m n H G} h := by
    obtain ⟨f, hfs, hf⟩ := exists_mem_eq_sSup_bounded_onFin hs m H
    rw [← hf]
    exact (f.mono_embedding h).trans
      (le_csSup (bddAbove_image_bounded_onFin s n G) (Set.mem_image_of_mem _ hfs))
  onFin_apex {n} G {G'} e := by
    refine le_antisymm ?_ ?_
    · obtain ⟨f, hfs, hf⟩ := exists_mem_eq_sSup_bounded_onFin hs (n + 1) G'
      rw [← hf, f.onFin_apex G e]
      exact Nat.add_le_add_left
        (le_csSup (bddAbove_image_bounded_onFin s n G) (Set.mem_image_of_mem _ hfs)) 1
    · obtain ⟨f, hfs, hf⟩ := exists_mem_eq_sSup_bounded_onFin hs n G
      rw [← hf, ← f.onFin_apex G e]
      exact le_csSup (bddAbove_image_bounded_onFin s (n + 1) G') (Set.mem_image_of_mem _ hfs)
  onFin_cliqueSum {k n₁ n₂ m G₁ G₂} g₁ g₂ {G} e := by
    refine le_antisymm ?_ (max_le ?_ ?_)
    · obtain ⟨f, hfs, hf⟩ := exists_mem_eq_sSup_bounded_onFin hs m G
      rw [← hf, f.onFin_cliqueSum g₁ g₂ e]
      exact max_le_max
        (le_csSup (bddAbove_image_bounded_onFin s n₁ G₁) (Set.mem_image_of_mem _ hfs))
        (le_csSup (bddAbove_image_bounded_onFin s n₂ G₂) (Set.mem_image_of_mem _ hfs))
    · obtain ⟨f, hfs, hf⟩ := exists_mem_eq_sSup_bounded_onFin hs n₁ G₁
      rw [← hf]
      exact (le_max_left _ (f.onFin n₂ G₂)).trans
        ((f.onFin_cliqueSum g₁ g₂ e).symm.trans_le
          (le_csSup (bddAbove_image_bounded_onFin s m G) (Set.mem_image_of_mem _ hfs)))
    · obtain ⟨f, hfs, hf⟩ := exists_mem_eq_sSup_bounded_onFin hs n₂ G₂
      rw [← hf]
      exact (le_max_right (f.onFin n₁ G₁) _).trans
        ((f.onFin_cliqueSum g₁ g₂ e).symm.trans_le
          (le_csSup (bddAbove_image_bounded_onFin s m G) (Set.mem_image_of_mem _ hfs)))
  onFin_le_bagWidth n G := by
    obtain ⟨f, _, hf⟩ := exists_mem_eq_sSup_bounded_onFin hs n G
    rw [← hf]
    exact f.onFin_le_bagWidth n G

/-- Supremum operation on `BoundedInducedSFunction`: pointwise supremum on nonempty sets and
`cliqueNumBoundedSFunction` on the empty set. -/
noncomputable instance instSupSetBoundedInducedSFunction : SupSet BoundedInducedSFunction where
  sSup s := @dite BoundedInducedSFunction s.Nonempty (Classical.propDecidable s.Nonempty)
    (fun hs ↦ BoundedInducedSFunction.sSupOfNonempty hs) (fun _ ↦ cliqueNumBoundedSFunction)

private lemma isLUB_sSup_bounded (s : Set BoundedInducedSFunction) : IsLUB s (sSup s) := by
  classical
  change IsLUB s
    (if hs : s.Nonempty then BoundedInducedSFunction.sSupOfNonempty hs
     else cliqueNumBoundedSFunction)
  split_ifs with hs
  · refine ⟨fun f hfs n G ↦
      le_csSup (bddAbove_image_bounded_onFin s n G) (Set.mem_image_of_mem _ hfs),
      fun u hu n G ↦ ?_⟩
    obtain ⟨f, hfs, hf⟩ := exists_mem_eq_sSup_bounded_onFin hs n G
    change sSup ((fun g : BoundedInducedSFunction ↦ g.onFin n G) '' s) ≤ u.onFin n G
    rw [← hf]
    exact hu hfs n G
  · rw [Set.not_nonempty_iff_eq_empty.mp hs]
    exact ⟨by simp, fun u _ ↦ cliqueNumBoundedSFunction_le u⟩

/-- Complete lattice structure on `BoundedInducedSFunction` under standard Lean axioms. -/
noncomputable instance instCompleteLatticeBoundedInducedSFunction :
    CompleteLattice BoundedInducedSFunction :=
  completeLatticeOfSup BoundedInducedSFunction (by exact isLUB_sSup_bounded)

@[simp]
theorem BoundedInducedSFunction.bot_eq_cliqueNumBoundedSFunction :
    (⊥ : BoundedInducedSFunction) = cliqueNumBoundedSFunction :=
  (le_bot_iff.mp (cliqueNumBoundedSFunction_le ⊥)).symm

@[simp]
theorem BoundedInducedSFunction.top_eq_bagWidthBoundedSFunction :
    (⊤ : BoundedInducedSFunction) = bagWidthBoundedSFunction :=
  (top_le_iff.mp (le_bagWidthBoundedSFunction ⊤)).symm

/-- Evaluation of `sSup s` for a nonempty family `s` of `BoundedInducedSFunction`s is the pointwise
supremum of evaluations. -/
theorem BoundedInducedSFunction.sSup_eval_of_nonempty {s : Set BoundedInducedSFunction}
    (hs : s.Nonempty) {V : Type*} [Finite V] (G : SimpleGraph V) :
    (sSup s).eval G = sSup ((fun f : BoundedInducedSFunction ↦ f.eval G) '' s) := by
  classical
  change (if h : s.Nonempty then sSupOfNonempty h else cliqueNumBoundedSFunction).eval G = _
  split_ifs
  rw [eval_def, InducedSubgraphSFunction.eval_def]
  refine congrArg sSup ?_
  ext k
  simp [eval_def, InducedSubgraphSFunction.eval_def]

/-- Binary join `f ⊔ g` on `BoundedInducedSFunction` evaluates as pointwise `max`. -/
@[simp]
theorem BoundedInducedSFunction.sup_eval (f g : BoundedInducedSFunction)
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    (f ⊔ g).eval G = max (f.eval G) (g.eval G) := by
  have hsup : f ⊔ g = sSup {f, g} := sSup_pair.symm
  rw [hsup, sSup_eval_of_nonempty (Set.insert_nonempty f {g})]
  have himg : (fun h : BoundedInducedSFunction ↦ h.eval G) ''
      ({f, g} : Set BoundedInducedSFunction) = {f.eval G, g.eval G} := by
    ext x
    simp
  rw [himg, csSup_pair]

/-- Explicit clique-prime infimum of a nonempty family `s` of `BoundedInducedSFunction`s. -/
noncomputable def BoundedInducedSFunction.sInfOfNonempty {s : Set BoundedInducedSFunction}
    (hs : s.Nonempty) : BoundedInducedSFunction where
  toInducedSubgraphSFunction :=
    InducedSubgraphSFunction.sInfOfNonempty
      (Set.Nonempty.image BoundedInducedSFunction.toInducedSubgraphSFunction hs)
  onFin_le_bagWidth n G := by
    obtain ⟨f₀, hf₀⟩ := id hs
    have hle :=
      (InducedSubgraphSFunction.isGLB_sInfOfNonempty
        (Set.Nonempty.image BoundedInducedSFunction.toInducedSubgraphSFunction hs)).1
        (Set.mem_image_of_mem _ hf₀) n G
    exact hle.trans (f₀.onFin_le_bagWidth n G)

private lemma isGLB_bounded_sInfOfNonempty {s : Set BoundedInducedSFunction} (hs : s.Nonempty) :
    IsGLB s (BoundedInducedSFunction.sInfOfNonempty hs) := by
  have hGLB := InducedSubgraphSFunction.isGLB_sInfOfNonempty
    (Set.Nonempty.image BoundedInducedSFunction.toInducedSubgraphSFunction hs)
  refine ⟨fun b hbs ↦ hGLB.1 (Set.mem_image_of_mem _ hbs), fun l hl ↦ hGLB.2 ?_⟩
  rintro _ ⟨b, hbs, rfl⟩
  exact hl hbs

/-- For every nonempty set `s : Set BoundedInducedSFunction`, `sInf s` coincides with the explicit
clique-prime infimum `BoundedInducedSFunction.sInfOfNonempty hs`. -/
theorem BoundedInducedSFunction.sInf_eq_sInfOfNonempty {s : Set BoundedInducedSFunction}
    (hs : s.Nonempty) : sInf s = BoundedInducedSFunction.sInfOfNonempty hs :=
  (isGLB_bounded_sInfOfNonempty hs).sInf_eq

private lemma bounded_sInf_eval_eq {s : Set BoundedInducedSFunction} (hs : s.Nonempty)
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    (sInf s).eval G =
      sSup ((fun U : Set V ↦
        sInf ((fun b : BoundedInducedSFunction ↦ b.eval (G.induce U)) '' s)) ''
        {U : Set V | IsCliquePrime (G.induce U)}) := by
  rw [BoundedInducedSFunction.sInf_eq_sInfOfNonempty hs, BoundedInducedSFunction.eval_def]
  change (InducedSubgraphSFunction.sInfOfNonempty
    (Set.Nonempty.image BoundedInducedSFunction.toInducedSubgraphSFunction hs)).eval G = _
  rw [sInfOfNonempty_eval_eq]
  refine congrArg sSup ?_
  ext k
  simp [Set.image_image, BoundedInducedSFunction.eval_def]

/-- On any clique-prime finite simple graph `P` and nonempty `s : Set BoundedInducedSFunction`,
`(sInf s).eval P` equals the pointwise infimum `sInf ((fun b ↦ b.eval P) '' s)`. -/
theorem BoundedInducedSFunction.sInf_eval_of_nonempty_of_isCliquePrime
    {s : Set BoundedInducedSFunction} (hs : s.Nonempty) {V : Type*} [Finite V]
    {P : SimpleGraph V} (hP : IsCliquePrime P) :
    (sInf s).eval P = sInf ((fun b : BoundedInducedSFunction ↦ b.eval P) '' s) := by
  rw [sInf_eq_sInfOfNonempty hs, eval_def]
  change (InducedSubgraphSFunction.sInfOfNonempty
    (Set.Nonempty.image BoundedInducedSFunction.toInducedSubgraphSFunction hs)).eval P = _
  rw [InducedSubgraphSFunction.sInfOfNonempty_eval_of_isCliquePrime _ hP, Set.image_image]
  rfl

/-- On any clique-prime finite simple graph `P`, the binary meet `f ⊓ g` of two
`BoundedInducedSFunction`s evaluates directly to `min (f.eval P) (g.eval P)`. -/
theorem BoundedInducedSFunction.inf_eval_of_isCliquePrime (f g : BoundedInducedSFunction)
    {V : Type*} [Finite V] {P : SimpleGraph V} (hP : IsCliquePrime P) :
    (f ⊓ g).eval P = min (f.eval P) (g.eval P) := by
  have hinf : f ⊓ g = sInf {f, g} := sInf_pair.symm
  rw [hinf, sInf_eval_of_nonempty_of_isCliquePrime (Set.insert_nonempty f {g}) hP]
  have himg : (fun h : BoundedInducedSFunction ↦ h.eval P) ''
      ({f, g} : Set BoundedInducedSFunction) = {f.eval P, g.eval P} := by
    ext x
    simp
  rw [himg, csInf_pair]

/-- **Repaired Halin Complete Distributivity Theorem** (Halin 1976, Section 4, Satz 4): in the
complete lattice `BoundedInducedSFunction`, binary meets distribute over arbitrary suprema and
binary joins distribute over arbitrary infima under standard Lean axioms. -/
theorem BoundedInducedSFunction.inf_sSup_and_sup_sInf :
    (∀ (a : BoundedInducedSFunction) (s : Set BoundedInducedSFunction),
      a ⊓ sSup s = ⨆ b ∈ s, a ⊓ b) ∧
    (∀ (a : BoundedInducedSFunction) (s : Set BoundedInducedSFunction),
      a ⊔ sInf s = ⨅ b ∈ s, a ⊔ b) := by
  refine ⟨fun a s ↦ le_antisymm ?_ (iSup₂_le fun b hb ↦ inf_le_inf_left a (le_sSup hb)),
    fun a s ↦ le_antisymm (le_iInf₂ fun b hb ↦ sup_le_sup_left (sInf_le hb) a) ?_⟩
  · by_cases hs : s.Nonempty
    · intro n G
      have hpair : a ⊓ sSup s = sInf {a, sSup s} := sInf_pair.symm
      rw [← BoundedInducedSFunction.eval_fin, hpair,
        bounded_sInf_eval_eq (Set.insert_nonempty a {sSup s})]
      refine csSup_le ((primeSet_nonempty G).image _) ?_
      rintro _ ⟨U, hU, rfl⟩
      dsimp only
      set P := G.induce U
      obtain ⟨b₀, hb₀s, hb₀_eq⟩ :=
        (Set.mem_image _ _ _).mp
          (Nat.sSup_mem (Set.Nonempty.image (fun b : BoundedInducedSFunction ↦ b.eval P) hs)
            ⟨P.bagWidth, by
              rintro _ ⟨b, _, rfl⟩
              exact b.eval_le_bagWidth P⟩)
      have himg : (fun d : BoundedInducedSFunction ↦ d.eval P) ''
          ({a, sSup s} : Set BoundedInducedSFunction) = {a.eval P, (sSup s).eval P} := by
        ext k
        simp
      rw [himg, csInf_pair, sSup_eval_of_nonempty hs P, ← hb₀_eq,
        ← inf_eval_of_isCliquePrime a b₀ hU]
      have hmono : (a ⊓ b₀).eval P ≤ (a ⊓ b₀).onFin n G :=
        ((a ⊓ b₀).toInducedSubgraphSFunction.eval_mono_embedding (Embedding.induce U)).trans_eq
          ((a ⊓ b₀).eval_fin G)
      exact hmono.trans (le_iSup₂ (f := fun b (_ : b ∈ s) ↦ a ⊓ b) b₀ hb₀s n G)
    · rw [Set.not_nonempty_iff_eq_empty.mp hs]
      simp
  · by_cases hs : s.Nonempty
    · intro n G
      have hiInf_eq : (⨅ b ∈ s, a ⊔ b) = sInf ((fun b ↦ a ⊔ b) '' s) := sInf_image.symm
      rw [← BoundedInducedSFunction.eval_fin, hiInf_eq,
        bounded_sInf_eval_eq (Set.Nonempty.image _ hs)]
      refine csSup_le ((primeSet_nonempty G).image _) ?_
      rintro _ ⟨U, hU, rfl⟩
      dsimp only
      set P := G.induce U
      obtain ⟨b₀, hb₀s, hb₀_eq⟩ :=
        (Set.mem_image _ _ _).mp
          (Nat.sInf_mem (Set.Nonempty.image (fun b : BoundedInducedSFunction ↦ b.eval P) hs))
      have hle_b₀ : sInf ((fun d : BoundedInducedSFunction ↦ d.eval P) '' ((fun b ↦ a ⊔ b) '' s)) ≤
          max (a.eval P) (b₀.eval P) :=
        (csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩
          (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hb₀s))).trans_eq (sup_eval a b₀ P)
      have haP : a.eval P ≤ a.onFin n G :=
        (a.toInducedSubgraphSFunction.eval_mono_embedding (Embedding.induce U)).trans_eq
          (a.eval_fin G)
      have hb₀P : b₀.eval P ≤ (sInf s).onFin n G := by
        rw [← (sInf s).eval_fin G, bounded_sInf_eval_eq hs, hb₀_eq]
        exact le_csSup (Set.toFinite _).bddAbove
          (Set.mem_image_of_mem
            (fun T : Set (Fin n) ↦
              sInf ((fun b : BoundedInducedSFunction ↦ b.eval (G.induce T)) '' s)) hU)
      have hmax : max (a.eval P) (b₀.eval P) ≤ (a ⊔ sInf s).onFin n G := by
        rw [← (a ⊔ sInf s).eval_fin G, sup_eval, a.eval_fin G, (sInf s).eval_fin G]
        exact max_le_max haP hb₀P
      exact hle_b₀.trans hmax
    · rw [Set.not_nonempty_iff_eq_empty.mp hs]
      simp

/-- Unconditional `CompleteDistribLattice` instance on `BoundedInducedSFunction` under standard
Lean axioms (`[propext, Classical.choice, Quot.sound]`). -/
noncomputable instance instCompleteDistribLatticeBoundedInducedSFunction :
    CompleteDistribLattice BoundedInducedSFunction :=
  CompleteDistribLattice.ofMinimalAxioms
    { inf_sSup_le_iSup_inf a s := (BoundedInducedSFunction.inf_sSup_and_sup_sInf.1 a s).le
      iInf_sup_le_sup_sInf a s := (BoundedInducedSFunction.inf_sSup_and_sup_sInf.2 a s).ge }

/-- Binary meet distributes over arbitrary suprema in `BoundedInducedSFunction`. -/
theorem BoundedInducedSFunction.inf_sSup_eq (a : BoundedInducedSFunction)
    (s : Set BoundedInducedSFunction) : a ⊓ sSup s = ⨆ b ∈ s, a ⊓ b :=
  BoundedInducedSFunction.inf_sSup_and_sup_sInf.1 a s

/-- Binary join distributes over arbitrary infima in `BoundedInducedSFunction`. -/
theorem BoundedInducedSFunction.sup_sInf_eq (a : BoundedInducedSFunction)
    (s : Set BoundedInducedSFunction) : a ⊔ sInf s = ⨅ b ∈ s, a ⊔ b :=
  BoundedInducedSFunction.inf_sSup_and_sup_sInf.2 a s

/-- Distributivity identity for evaluating `(a ⊔ b) ⊓ (a ⊔ c)` on any finite simple graph `G`. -/
theorem BoundedInducedSFunction.eval_sup_inf_eq (a b c : BoundedInducedSFunction)
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    ((a ⊔ b) ⊓ (a ⊔ c)).eval G = max (a.eval G) ((b ⊓ c).eval G) := by
  rw [← sup_inf_left, sup_eval]

/-- The canonical order-embedding `HalinSFunction.toBoundedInducedSFunction` preserves nonempty
suprema. -/
theorem HalinSFunction.toBoundedInducedSFunction_sSup_of_nonempty {s : Set HalinSFunction}
    (hs : s.Nonempty) :
    HalinSFunction.toBoundedInducedSFunction (sSup s) =
      sSup (HalinSFunction.toBoundedInducedSFunction '' s) := by
  ext n G
  rw [← BoundedInducedSFunction.eval_fin, ← BoundedInducedSFunction.eval_fin,
    HalinSFunction.toBoundedInducedSFunction_eval, HalinSFunction.sSup_eval_of_nonempty hs,
    BoundedInducedSFunction.sSup_eval_of_nonempty (Set.Nonempty.image _ hs), Set.image_image]
  simp only [HalinSFunction.toBoundedInducedSFunction_eval]

end BoundedCompleteDistribLattice

end SimpleGraph
