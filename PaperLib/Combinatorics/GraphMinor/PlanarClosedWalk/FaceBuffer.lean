module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.GluePlanar

/-!
# Infinite-Face Buffer Graph and Rotation Scheme

Given a graph `G` with rotation scheme `R`, this module inserts a vertex-disjoint bi-infinite rim
buffer along every infinite face of `(G, R)`. The resulting graph `bufGraph G R` on
`BufV G R := V ⊕ InfDart R` equipped with `bufRotScheme R` has the following key properties:

* Every original finite face of `(G, R)` is preserved verbatim, while every infinite-face edge and
  corner is triangulated against the new rim vertices.
* The only remaining infinite faces of `(bufGraph G R, bufRotScheme R)` are the pairwise
  vertex-disjoint bi-infinite outer rims (one per infinite face of `(G, R)`).
* `bufRetract : BufV G R → V` preserves `WalkStep` and has section `Sum.inl`.
* When `G` is locally finite, 3-connected, and `R` is locally planar, `bufGraph G R` is locally
  finite and 3-connected, and every orientation-preserving automorphism of `(G, R)` lifts to an
  automorphism of `bufGraph G R`.

## Main declarations

* `SimpleGraph.InfDart`, `SimpleGraph.infFacePerm`, `SimpleGraph.InfFace`: infinite-face darts,
  their facial successor permutation, and the set of infinite faces.
* `SimpleGraph.BufV`, `SimpleGraph.bufGraph`, `SimpleGraph.bufRetract`: the buffered graph and its
  walk-step-preserving retraction to `G`.
* `SimpleGraph.bufGraphLocallyFinite`, `SimpleGraph.bufGraph_isVertexConnected_three`: local
  finiteness and 3-connectivity of `bufGraph G R`.
* `SimpleGraph.bufRotScheme`: exact rotation scheme on `bufGraph G R`, with explicit `rot` and
  `facePerm` evaluation lemmas.
* `SimpleGraph.bufIsoOfOrientPres`, `SimpleGraph.infFaceEquivOfOrientPres`: lifts of
  `orientPresSubgroup R` to `bufGraph G R` and `InfFace G R`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Infinite-Face Darts and Faces -/

section InfFaceDarts

variable {V : Type*}

/-- Darts of `G` lying on an infinite face of `R`. -/
abbrev InfDart {G : SimpleGraph V} (R : G.RotationScheme) :=
  {d : G.Dart // ¬ R.HasFiniteFace d}

lemma RotationScheme.hasFiniteFace_facePerm_iff {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) : R.HasFiniteFace (R.facePerm d) ↔ R.HasFiniteFace d :=
  (R.hasFiniteFace_sameCycle ⟨1, rfl⟩).symm

lemma RotationScheme.hasFiniteFace_facePerm_inv_iff {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) : R.HasFiniteFace (R.facePerm⁻¹ d) ↔ R.HasFiniteFace d :=
  (R.hasFiniteFace_sameCycle ⟨-1, rfl⟩).symm

lemma RotationScheme.hasFiniteFace_symm_iff_rot {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) : R.HasFiniteFace d.symm ↔ R.HasFiniteFace (R.rot d) := by
  have h : R.facePerm d.symm = R.rot d := by rw [RotationScheme.facePerm_apply, Dart.symm_symm]
  rw [← h, R.hasFiniteFace_facePerm_iff]

/-- Restriction of `R.facePerm` to infinite-face darts `InfDart R`. -/
def infFacePerm {G : SimpleGraph V} (R : G.RotationScheme) : Equiv.Perm (InfDart R) where
  toFun d := ⟨R.facePerm d.1, fun h ↦ d.2 ((R.hasFiniteFace_facePerm_iff d.1).mp h)⟩
  invFun d := ⟨R.facePerm⁻¹ d.1, fun h ↦ d.2 ((R.hasFiniteFace_facePerm_inv_iff d.1).mp h)⟩
  left_inv d := Subtype.ext (R.facePerm.symm_apply_apply d.1)
  right_inv d := Subtype.ext (R.facePerm.apply_symm_apply d.1)

@[simp] lemma infFacePerm_val {G : SimpleGraph V} (R : G.RotationScheme) (d : InfDart R) :
    (infFacePerm R d).1 = R.facePerm d.1 := rfl

lemma infFacePerm_inv_val {G : SimpleGraph V} (R : G.RotationScheme) (d : InfDart R) :
    ((infFacePerm R)⁻¹ d).1 = R.facePerm⁻¹ d.1 := rfl

lemma infFacePerm_zpow_val {G : SimpleGraph V} (R : G.RotationScheme) (d : InfDart R) (k : ℤ) :
    ((infFacePerm R ^ k) d).1 = (R.facePerm ^ k) d.1 := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, infFacePerm_val, ih,
      zpow_add, zpow_one, Equiv.Perm.mul_apply]
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      infFacePerm_inv_val, ih, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]

lemma infFacePerm_ne_self {G : SimpleGraph V} (R : G.RotationScheme) (d : InfDart R) :
    infFacePerm R d ≠ d := fun h ↦
  d.2 ⟨1, Nat.one_pos, by rw [pow_one]; exact congrArg Subtype.val h⟩

lemma infFacePerm_apply_ne_symm {G : SimpleGraph V} (R : G.RotationScheme) {d₁ d₂ : InfDart R}
    (h : infFacePerm R d₁ = d₂) : infFacePerm R d₂ ≠ d₁ := fun h' ↦
  d₁.2 ⟨2, by decide, by
    rw [pow_two, Equiv.Perm.mul_apply]
    exact congrArg Subtype.val (h ▸ h')⟩

lemma infFacePerm_ne_inv {G : SimpleGraph V} (R : G.RotationScheme) (d : InfDart R) :
    infFacePerm R d ≠ (infFacePerm R)⁻¹ d := fun h ↦
  infFacePerm_apply_ne_symm R rfl (by rw [h]; exact (infFacePerm R).apply_symm_apply d)

lemma infFacePerm_inv_snd {G : SimpleGraph V} (R : G.RotationScheme) (d : InfDart R) :
    ((infFacePerm R)⁻¹ d).1.snd = d.1.fst :=
  R.snd_of_eq_facePerm_inv rfl

/-- The quotient of infinite-face darts modulo `infFacePerm`-cycles, i.e., infinite faces. -/
abbrev InfFace (G : SimpleGraph V) (R : G.RotationScheme) :=
  Quotient (Equiv.Perm.SameCycle.setoid (infFacePerm R))

lemma infFacePerm_zpow_fst_injective {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    (d : InfDart R) :
    Function.Injective (fun k : ℤ ↦ ((infFacePerm R ^ k) d).1.fst) := by
  intro i j hij
  exact hL.facePerm_zpow_fst_injective h3 d.2
    (by simpa only [infFacePerm_zpow_val] using hij)

lemma infFacePerm_zpow_injective {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    (d : InfDart R) :
    Function.Injective (fun k : ℤ ↦ (infFacePerm R ^ k) d) := fun _ _ h ↦
  infFacePerm_zpow_fst_injective h3 hL d (congrArg (fun z : InfDart R ↦ z.1.fst) h)

lemma infFacePerm_snd_ne_fst {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    (d : InfDart R) : (infFacePerm R d).1.snd ≠ d.1.fst := by
  intro h
  have h2 : ((R.facePerm ^ (2 : ℤ)) d.1).fst = ((R.facePerm ^ (0 : ℤ)) d.1).fst := by
    change (R.facePerm (R.facePerm d.1)).fst = d.1.fst
    rw [R.fst_facePerm]; exact h
  have h20 : (2 : ℤ) = 0 := hL.facePerm_zpow_fst_injective h3 d.2 h2
  omega

lemma infFacePerm_snd_ne_snd {G : SimpleGraph V} {R : G.RotationScheme}
    (d : InfDart R) : (infFacePerm R d).1.snd ≠ d.1.snd :=
  ((R.fst_facePerm d.1) ▸ (infFacePerm R d).1.adj.ne).symm

end InfFaceDarts

/-! ### 2. Buffered Graph, Local Finiteness, 3-Connectivity, Retraction, and Automorphisms -/

section BufferGraph

variable {V : Type*}

/-- Vertex set of the infinite-face buffered graph: original vertices plus one rim vertex per
infinite-face dart. -/
abbrev BufV (G : SimpleGraph V) (R : G.RotationScheme) := V ⊕ InfDart R

/-- The infinite-face buffered graph `bufGraph G R`: original edges of `G`, triangles connecting
each infinite-face dart vertex `.inr d` to `d.1.fst` and `d.1.snd`, and bi-infinite rim edges
connecting `.inr d` to `.inr (infFacePerm R d)`. -/
def bufGraph (G : SimpleGraph V) (R : G.RotationScheme) : SimpleGraph (BufV G R) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl v, .inr d => d.1.fst = v ∨ d.1.snd = v
    | .inr d, .inl v => d.1.fst = v ∨ d.1.snd = v
    | .inr d₁, .inr d₂ => infFacePerm R d₁ = d₂ ∨ infFacePerm R d₂ = d₁
  symm := ⟨fun x y h ↦ by
    rcases x with u | d₁ <;> rcases y with v | d₂
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | d
    · exact G.loopless.irrefl u h
    · rcases h with h | h <;> exact infFacePerm_ne_self R d h⟩

@[simp] lemma bufGraph_adj_inl_inl (G : SimpleGraph V) (R : G.RotationScheme) (u v : V) :
    (bufGraph G R).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

@[simp] lemma bufGraph_adj_inl_inr (G : SimpleGraph V) (R : G.RotationScheme) (v : V)
    (d : InfDart R) :
    (bufGraph G R).Adj (.inl v) (.inr d) ↔ d.1.fst = v ∨ d.1.snd = v := Iff.rfl

@[simp] lemma bufGraph_adj_inr_inl (G : SimpleGraph V) (R : G.RotationScheme) (d : InfDart R)
    (v : V) :
    (bufGraph G R).Adj (.inr d) (.inl v) ↔ d.1.fst = v ∨ d.1.snd = v := Iff.rfl

@[simp] lemma bufGraph_adj_inr_inr (G : SimpleGraph V) (R : G.RotationScheme)
    (d₁ d₂ : InfDart R) :
    (bufGraph G R).Adj (.inr d₁) (.inr d₂) ↔
      infFacePerm R d₁ = d₂ ∨ infFacePerm R d₂ = d₁ := Iff.rfl

/-- Retraction from `BufV G R` back to `V`, sending `.inr d` to `d.1.fst`. -/
def bufRetract (G : SimpleGraph V) (R : G.RotationScheme) : BufV G R → V
  | .inl v => v
  | .inr d => d.1.fst

@[simp] lemma bufRetract_inl (G : SimpleGraph V) (R : G.RotationScheme) (v : V) :
    bufRetract G R (.inl v) = v := rfl

@[simp] lemma bufRetract_inr (G : SimpleGraph V) (R : G.RotationScheme) (d : InfDart R) :
    bufRetract G R (.inr d) = d.1.fst := rfl

/-- `bufRetract` preserves `WalkStep`. -/
lemma bufRetract_walkStep (G : SimpleGraph V) (R : G.RotationScheme) {x y : BufV G R}
    (h : (bufGraph G R).WalkStep x y) :
    G.WalkStep (bufRetract G R x) (bufRetract G R y) := by
  rcases h with rfl | hadj
  · exact Or.inl rfl
  · rcases x with u | d₁ <;> rcases y with v | d₂
    · exact Or.inr hadj
    · rcases hadj with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr d₂.1.adj.symm
    · rcases hadj with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr d₁.1.adj
    · rcases hadj with rfl | rfl
      · exact Or.inr (by
          simp only [bufRetract_inr, infFacePerm_val, R.fst_facePerm]; exact d₁.1.adj)
      · exact Or.inr (by
          simp only [bufRetract_inr, infFacePerm_val, R.fst_facePerm]; exact d₂.1.adj.symm)

/-- Local finiteness of `bufGraph G R`. -/
@[instance_reducible]
noncomputable def bufGraphLocallyFinite (G : SimpleGraph V) [G.LocallyFinite]
    (R : G.RotationScheme) : (bufGraph G R).LocallyFinite := by
  classical
  intro x
  have hfin : ((bufGraph G R).neighborSet x).Finite := by
    rcases x with v | d
    · have hsub : (bufGraph G R).neighborSet (.inl v) ⊆
          (Sum.inl '' (G.neighborFinset v : Set V)) ∪
            (Sum.inr '' {d : InfDart R | d.1.fst = v}) ∪
            (Sum.inr '' {d : InfDart R | d.1.snd = v}) := by
        rintro (w | d) hw
        · exact Or.inl (Or.inl ⟨w, by simpa [G.mem_neighborFinset] using hw, rfl⟩)
        · rcases hw with hf | hs
          · exact Or.inl (Or.inr ⟨d, hf, rfl⟩)
          · exact Or.inr ⟨d, hs, rfl⟩
      have hf1 : ({d : InfDart R | d.1.fst = v}).Finite := by
        refine Set.Finite.of_finite_image (f := fun d : InfDart R ↦ d.1.snd) ?_ ?_
        · exact (G.neighborFinset v).finite_toSet.subset (fun w ⟨d, hd, hdw⟩ ↦ by
            rw [Finset.mem_coe, G.mem_neighborFinset]
            exact hd ▸ hdw ▸ d.1.adj)
        · intro a ha b hb hab
          exact Subtype.ext (Dart.ext _ _ (Prod.ext (ha.trans hb.symm) hab))
      have hf2 : ({d : InfDart R | d.1.snd = v}).Finite := by
        refine Set.Finite.of_finite_image (f := fun d : InfDart R ↦ d.1.fst) ?_ ?_
        · exact (G.neighborFinset v).finite_toSet.subset (fun w ⟨d, hd, hdw⟩ ↦ by
            rw [Finset.mem_coe, G.mem_neighborFinset]
            exact hd ▸ hdw ▸ d.1.adj.symm)
        · intro a ha b hb hab
          exact Subtype.ext (Dart.ext _ _ (Prod.ext hab (ha.trans hb.symm)))
      exact (((G.neighborFinset v).finite_toSet.image Sum.inl).union
        (hf1.image Sum.inr)).union (hf2.image Sum.inr) |>.subset hsub
    · have hsub : (bufGraph G R).neighborSet (.inr d) ⊆
          ({.inl d.1.fst, .inl d.1.snd,
            .inr (infFacePerm R d), .inr ((infFacePerm R)⁻¹ d)} : Set (BufV G R)) := by
        rintro (v | d') hv
        · rcases hv with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rcases hv with rfl | h2
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (congrArg Sum.inr (by
              rw [← h2]; exact ((infFacePerm R).symm_apply_apply d').symm))))
      exact (Set.toFinite _).subset hsub
  exact hfin.fintype

/-- **3-Connectivity of `bufGraph G R`**: when `G` is locally finite and 3-connected and `R` is
locally planar, `bufGraph G R` is 3-connected. -/
theorem bufGraph_isVertexConnected_three {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R) :
    (bufGraph G R).IsVertexConnected 3 := by
  classical
  have hcard4 : (4 : ENat) ≤ ENat.card (BufV G R) :=
    le_trans (isVertexConnected_iff.mp h3).1 (ENat.card_le_card_of_injective Sum.inl_injective)
  rw [isVertexConnected_iff]
  refine ⟨hcard4, fun {S} hS p q ↦ ?_⟩
  let SV : Set V := {v : V | .inl v ∈ S}
  have hSV_lt : SV.encard < 3 := by
    calc SV.encard = (Sum.inl '' SV : Set (BufV G R)).encard :=
          (Function.Injective.encard_image Sum.inl_injective SV).symm
      _ ≤ S.encard := Set.encard_le_encard (fun _ ⟨_, hv, h⟩ ↦ h ▸ hv)
      _ < 3 := hS
  have hGconn : (G.induce SVᶜ).Preconnected := (isVertexConnected_iff.mp h3).2 hSV_lt
  have hreach_inl : ∀ (u v : V) (hu : .inl u ∉ S) (hv : .inl v ∉ S),
      ((bufGraph G R).induce Sᶜ).Reachable ⟨.inl u, hu⟩ ⟨.inl v, hv⟩ := by
    intro u v hu hv
    obtain ⟨w⟩ := hGconn ⟨u, hu⟩ ⟨v, hv⟩
    let φ : G.induce SVᶜ →g (bufGraph G R).induce Sᶜ :=
      { toFun := fun x ↦ ⟨.inl x.1, x.2⟩
        map_rel' := id }
    exact ⟨w.map φ⟩
  have hto_inl : ∀ x : (Sᶜ : Set (BufV G R)),
      ∃ (v : V) (hv : .inl v ∉ S),
        ((bufGraph G R).induce Sᶜ).Reachable x ⟨.inl v, hv⟩ := by
    rintro ⟨v | d, hx⟩
    · exact ⟨v, hx, .refl _⟩
    · by_cases h1 : (.inl d.1.fst : BufV G R) ∉ S
      · refine ⟨d.1.fst, h1, SimpleGraph.Adj.reachable ?_⟩
        exact Or.inl rfl
      · by_cases h2 : (.inl d.1.snd : BufV G R) ∉ S
        · refine ⟨d.1.snd, h2, SimpleGraph.Adj.reachable ?_⟩
          exact Or.inr rfl
        · push Not at h1 h2
          have hpair_sub : ({.inl d.1.fst, .inl d.1.snd} : Set (BufV G R)) ⊆ S := by
            rintro z (rfl | rfl) <;> assumption
          have hpair_card : ({.inl d.1.fst, .inl d.1.snd} : Set (BufV G R)).encard = 2 :=
            Set.encard_pair (fun h ↦ d.1.adj.ne (Sum.inl.inj h))
          have hS_eq : S = {.inl d.1.fst, .inl d.1.snd} := by
            by_contra hne
            have hss : ({.inl d.1.fst, .inl d.1.snd} : Set (BufV G R)) ⊂ S :=
              ssubset_iff_subset_ne.mpr ⟨hpair_sub, Ne.symm hne⟩
            obtain ⟨z, hzS, hznot⟩ := Set.exists_of_ssubset hss
            have h3le : (3 : ENat) ≤ S.encard := by
              calc (3 : ENat) = 2 + 1 := by decide
                _ = ({.inl d.1.fst, .inl d.1.snd} : Set (BufV G R)).encard + 1 := by
                    rw [hpair_card]
                _ = (insert z ({.inl d.1.fst, .inl d.1.snd} : Set (BufV G R))).encard :=
                    (Set.encard_insert_of_notMem hznot).symm
                _ ≤ S.encard := Set.encard_le_encard (Set.insert_subset hzS hpair_sub)
            exact not_lt_of_ge h3le hS
          let d' := infFacePerm R d
          have hd'_not : (.inr d' : BufV G R) ∉ S := by
            rw [hS_eq]; rintro (h | h) <;> exact Sum.inr_ne_inl h
          have hv2_not : (.inl d'.1.snd : BufV G R) ∉ S := by
            rw [hS_eq]
            rintro (h | h)
            · exact infFacePerm_snd_ne_fst h3 hL d (Sum.inl.inj h)
            · exact infFacePerm_snd_ne_snd d (Sum.inl.inj h)
          have hstep1 : ((bufGraph G R).induce Sᶜ).Adj ⟨.inr d, hx⟩ ⟨.inr d', hd'_not⟩ :=
            Or.inl rfl
          have hstep2 : ((bufGraph G R).induce Sᶜ).Adj
              ⟨.inr d', hd'_not⟩ ⟨.inl d'.1.snd, hv2_not⟩ :=
            Or.inr rfl
          exact ⟨d'.1.snd, hv2_not, hstep1.reachable.trans hstep2.reachable⟩
  obtain ⟨u, hu, hp⟩ := hto_inl p
  obtain ⟨v, hv, hq⟩ := hto_inl q
  exact (hp.trans (hreach_inl u v hu hv)).trans hq.symm

/-- Lift of an orientation-preserving automorphism `g : orientPresSubgroup R` to `InfDart R`. -/
def infDartEquivOfOrientPres {G : SimpleGraph V} {R : G.RotationScheme}
    (g : orientPresSubgroup R) : InfDart R ≃ InfDart R where
  toFun d := ⟨g.1.dartEquiv d.1, fun ⟨n, hn, hfix⟩ ↦ d.2 ⟨n, hn, by
    have hpow : ∀ k : ℕ, (R.facePerm ^ k) (g.1.dartEquiv d.1) =
        g.1.dartEquiv ((R.facePerm ^ k) d.1) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, ← orientPresSubgroup_smul_facePerm g,
          Equiv.Perm.mul_apply]
    rw [hpow n] at hfix
    exact g.1.dartEquiv.injective hfix⟩⟩
  invFun d := ⟨g.1.symm.dartEquiv d.1, fun ⟨n, hn, hfix⟩ ↦ d.2 ⟨n, hn, by
    have hpow : ∀ k : ℕ, (R.facePerm ^ k) (g.1.symm.dartEquiv d.1) =
        g.1.symm.dartEquiv ((R.facePerm ^ k) d.1) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        have hstep : R.facePerm (g.1.symm.dartEquiv ((R.facePerm ^ j) d.1)) =
            g.1.symm.dartEquiv (R.facePerm ((R.facePerm ^ j) d.1)) := by
          apply g.1.dartEquiv.injective
          have hc : ∀ e : G.Dart, g.1.dartEquiv (g.1.symm.dartEquiv e) = e := fun e ↦
            Dart.ext _ _ (Prod.ext (g.1.apply_symm_apply e.fst) (g.1.apply_symm_apply e.snd))
          rw [orientPresSubgroup_smul_facePerm g, hc, hc]
        rw [hstep, Equiv.Perm.mul_apply]
    rw [hpow n] at hfix
    exact g.1.symm.dartEquiv.injective hfix⟩⟩
  left_inv d := Subtype.ext (Dart.ext _ _
    (Prod.ext (g.1.symm_apply_apply d.1.fst) (g.1.symm_apply_apply d.1.snd)))
  right_inv d := Subtype.ext (Dart.ext _ _
    (Prod.ext (g.1.apply_symm_apply d.1.fst) (g.1.apply_symm_apply d.1.snd)))

@[simp] lemma infDartEquivOfOrientPres_val {G : SimpleGraph V} {R : G.RotationScheme}
    (g : orientPresSubgroup R) (d : InfDart R) :
    (infDartEquivOfOrientPres g d).1 = g.1.dartEquiv d.1 := rfl

lemma infDartEquivOfOrientPres_comm {G : SimpleGraph V} {R : G.RotationScheme}
    (g : orientPresSubgroup R) (d : InfDart R) :
    infDartEquivOfOrientPres g (infFacePerm R d) =
      infFacePerm R (infDartEquivOfOrientPres g d) :=
  Subtype.ext (orientPresSubgroup_smul_facePerm g d.1)

/-- Induced bijection on infinite faces `InfFace G R` from `g : orientPresSubgroup R`. -/
def infFaceEquivOfOrientPres {G : SimpleGraph V} {R : G.RotationScheme}
    (g : orientPresSubgroup R) : InfFace G R ≃ InfFace G R :=
  have hpow : ∀ (h : orientPresSubgroup R) (d : InfDart R) (k : ℤ),
      infDartEquivOfOrientPres h ((infFacePerm R ^ k) d) =
        (infFacePerm R ^ k) (infDartEquivOfOrientPres h d) := fun h d k ↦ by
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + n by omega, zpow_add, zpow_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, infDartEquivOfOrientPres_comm, ih]
    | pred n ih =>
      have hinv : ∀ e : InfDart R, infDartEquivOfOrientPres h ((infFacePerm R)⁻¹ e) =
          (infFacePerm R)⁻¹ (infDartEquivOfOrientPres h e) := fun e ↦ by
        apply (infFacePerm R).injective
        rw [← infDartEquivOfOrientPres_comm]
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      rw [show -(n : ℤ) - 1 = (-1) + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, ih]
  { toFun := Quotient.map' (infDartEquivOfOrientPres g)
      (fun a b ⟨k, hk⟩ ↦ ⟨k, by rw [← hpow g a k, hk]⟩)
    invFun := Quotient.map' (infDartEquivOfOrientPres g⁻¹)
      (fun a b ⟨k, hk⟩ ↦ ⟨k, by rw [← hpow g⁻¹ a k, hk]⟩)
    left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ by
      change ⟦infDartEquivOfOrientPres g⁻¹ (infDartEquivOfOrientPres g d)⟧ = ⟦d⟧
      congr 1; apply Subtype.ext; apply Dart.ext; apply Prod.ext
      · exact g.1.symm_apply_apply d.1.fst
      · exact g.1.symm_apply_apply d.1.snd
    right_inv := fun q ↦ Quotient.inductionOn q fun d ↦ by
      change ⟦infDartEquivOfOrientPres g (infDartEquivOfOrientPres g⁻¹ d)⟧ = ⟦d⟧
      congr 1; apply Subtype.ext; apply Dart.ext; apply Prod.ext
      · exact g.1.apply_symm_apply d.1.fst
      · exact g.1.apply_symm_apply d.1.snd }

@[simp] lemma infFaceEquivOfOrientPres_mk {G : SimpleGraph V} {R : G.RotationScheme}
    (g : orientPresSubgroup R) (d : InfDart R) :
    infFaceEquivOfOrientPres g ⟦d⟧ = ⟦infDartEquivOfOrientPres g d⟧ := rfl

/-- Lift of `g : orientPresSubgroup R` to a graph automorphism of `bufGraph G R`. -/
def bufIsoOfOrientPres {G : SimpleGraph V} {R : G.RotationScheme}
    (g : orientPresSubgroup R) : bufGraph G R ≃g bufGraph G R where
  toEquiv := Equiv.sumCongr g.1.toEquiv (infDartEquivOfOrientPres g)
  map_rel_iff' := by
    rintro (u | d₁) (v | d₂)
    · exact g.1.map_rel_iff
    · change g.1 d₂.1.fst = g.1 u ∨ g.1 d₂.1.snd = g.1 u ↔
        d₂.1.fst = u ∨ d₂.1.snd = u
      simp [g.1.injective.eq_iff]
    · change g.1 d₁.1.fst = g.1 v ∨ g.1 d₁.1.snd = g.1 v ↔
        d₁.1.fst = v ∨ d₁.1.snd = v
      simp [g.1.injective.eq_iff]
    · change infFacePerm R (infDartEquivOfOrientPres g d₁) = infDartEquivOfOrientPres g d₂ ∨
          infFacePerm R (infDartEquivOfOrientPres g d₂) = infDartEquivOfOrientPres g d₁ ↔
        infFacePerm R d₁ = d₂ ∨ infFacePerm R d₂ = d₁
      rw [← infDartEquivOfOrientPres_comm, ← infDartEquivOfOrientPres_comm]
      simp [(infDartEquivOfOrientPres g).injective.eq_iff]

@[simp] lemma bufIsoOfOrientPres_inl {G : SimpleGraph V} {R : G.RotationScheme}
    (g : orientPresSubgroup R) (v : V) :
    bufIsoOfOrientPres g (.inl v) = .inl (g.1 v) := rfl

@[simp] lemma bufIsoOfOrientPres_inr {G : SimpleGraph V} {R : G.RotationScheme}
    (g : orientPresSubgroup R) (d : InfDart R) :
    bufIsoOfOrientPres g (.inr d) = .inr (infDartEquivOfOrientPres g d) := rfl

end BufferGraph

/-! ### 3. Buffer Rotation Scheme and Exact Face Structure -/

section BufferRotation

variable {V : Type*}

lemma RotationScheme.fst_rot_inv {G : SimpleGraph V} (R : G.RotationScheme) (d : G.Dart) :
    (R.rot⁻¹ d).fst = d.fst := by
  have h := R.fst_rot (R.rot⁻¹ d)
  rw [show R.rot (R.rot⁻¹ d) = d from R.rot.apply_symm_apply d] at h
  exact h.symm

lemma RotationScheme.hasFiniteFace_rot_inv_symm_iff {G : SimpleGraph V} (R : G.RotationScheme)
    (d : G.Dart) : R.HasFiniteFace (R.rot⁻¹ d).symm ↔ R.HasFiniteFace d := by
  rw [R.hasFiniteFace_symm_iff_rot, show R.rot (R.rot⁻¹ d) = d from R.rot.apply_symm_apply d]

/-- Forward rotation map on darts of `bufGraph G R`. -/
noncomputable def bufRotFun {G : SimpleGraph V} (R : G.RotationScheme) :
    (bufGraph G R).Dart → (bufGraph G R).Dart
  | ⟨(.inl u, .inl v), hadj⟩ =>
    @dite _ (R.HasFiniteFace (⟨(u, v), hadj⟩ : G.Dart).symm) (Classical.propDecidable _)
      (fun _ ↦ ⟨(.inl u, .inl (R.rot ⟨(u, v), hadj⟩).snd),
        Eq.subst (motive := fun x ↦ G.Adj x (R.rot ⟨(u, v), hadj⟩).snd)
          (R.fst_rot ⟨(u, v), hadj⟩) (R.rot ⟨(u, v), hadj⟩).adj⟩)
      (fun h ↦ ⟨(.inl u, .inr ⟨(⟨(u, v), hadj⟩ : G.Dart).symm, h⟩), Or.inr rfl⟩)
  | ⟨(.inl u, .inr d₂), hadj⟩ =>
    @dite _ (d₂.1.snd = u) (Classical.propDecidable _)
      (fun hs ↦ ⟨(.inl u, .inr (infFacePerm R d₂)),
        Or.inl ((R.fst_facePerm d₂.1).trans hs)⟩)
      (fun hs ↦ ⟨(.inl u, .inl d₂.1.snd), (hadj.resolve_right hs) ▸ d₂.1.adj⟩)
  | ⟨(.inr d₁, .inl v), _⟩ =>
    @dite _ (d₁.1.snd = v) (Classical.propDecidable _)
      (fun _ ↦ ⟨(.inr d₁, .inl d₁.1.fst), Or.inl rfl⟩)
      (fun _ ↦ ⟨(.inr d₁, .inr ((infFacePerm R)⁻¹ d₁)),
        Or.inr ((infFacePerm R).apply_symm_apply d₁)⟩)
  | ⟨(.inr d₁, .inr d₂), _⟩ =>
    @dite _ (infFacePerm R d₁ = d₂) (Classical.propDecidable _)
      (fun _ ↦ ⟨(.inr d₁, .inl d₁.1.snd), Or.inr rfl⟩)
      (fun _ ↦ ⟨(.inr d₁, .inr (infFacePerm R d₁)), Or.inl rfl⟩)

/-- Inverse rotation map on darts of `bufGraph G R`. -/
noncomputable def bufRotInvFun {G : SimpleGraph V} (R : G.RotationScheme) :
    (bufGraph G R).Dart → (bufGraph G R).Dart
  | ⟨(.inl u, .inl v), hadj⟩ =>
    @dite _ (R.HasFiniteFace (⟨(u, v), hadj⟩ : G.Dart)) (Classical.propDecidable _)
      (fun _ ↦ ⟨(.inl u, .inl (R.rot⁻¹ ⟨(u, v), hadj⟩).snd),
        Eq.subst (motive := fun x ↦ G.Adj x (R.rot⁻¹ ⟨(u, v), hadj⟩).snd)
          (R.fst_rot_inv ⟨(u, v), hadj⟩) (R.rot⁻¹ ⟨(u, v), hadj⟩).adj⟩)
      (fun h ↦ ⟨(.inl u, .inr ⟨⟨(u, v), hadj⟩, h⟩), Or.inl rfl⟩)
  | ⟨(.inl u, .inr d₂), hadj⟩ =>
    @dite _ (d₂.1.fst = u) (Classical.propDecidable _)
      (fun hf ↦ ⟨(.inl u, .inr ((infFacePerm R)⁻¹ d₂)),
        Or.inr ((infFacePerm_inv_snd R d₂).trans hf)⟩)
      (fun hf ↦ ⟨(.inl u, .inl d₂.1.fst), (hadj.resolve_left hf) ▸ d₂.1.adj.symm⟩)
  | ⟨(.inr d₁, .inl v), _⟩ =>
    @dite _ (d₁.1.snd = v) (Classical.propDecidable _)
      (fun _ ↦ ⟨(.inr d₁, .inr (infFacePerm R d₁)), Or.inl rfl⟩)
      (fun _ ↦ ⟨(.inr d₁, .inl d₁.1.snd), Or.inr rfl⟩)
  | ⟨(.inr d₁, .inr d₂), _⟩ =>
    @dite _ (infFacePerm R d₁ = d₂) (Classical.propDecidable _)
      (fun _ ↦ ⟨(.inr d₁, .inr ((infFacePerm R)⁻¹ d₁)),
        Or.inr ((infFacePerm R).apply_symm_apply d₁)⟩)
      (fun _ ↦ ⟨(.inr d₁, .inl d₁.1.fst), Or.inl rfl⟩)

/-- The rotation permutation on darts of `bufGraph G R`. -/
noncomputable def bufRotPerm {G : SimpleGraph V} (R : G.RotationScheme) :
    Equiv.Perm (bufGraph G R).Dart where
  toFun := bufRotFun R
  invFun := bufRotInvFun R
  left_inv d := by
    classical
    rcases d with ⟨⟨u | d₁, v | d₂⟩, hadj⟩
    · by_cases h : R.HasFiniteFace (⟨(u, v), hadj⟩ : G.Dart).symm
      · simp only [bufRotFun, h, ↓reduceDIte]
        have hrot_fin : R.HasFiniteFace (R.rot ⟨(u, v), hadj⟩) :=
          (R.hasFiniteFace_symm_iff_rot ⟨(u, v), hadj⟩).mp h
        have ha_eq : (⟨(u, (R.rot ⟨(u, v), hadj⟩).snd),
            Eq.subst (motive := fun x ↦ G.Adj x (R.rot ⟨(u, v), hadj⟩).snd)
              (R.fst_rot ⟨(u, v), hadj⟩) (R.rot ⟨(u, v), hadj⟩).adj⟩ : G.Dart) =
            R.rot ⟨(u, v), hadj⟩ :=
          Dart.ext _ _ (Prod.ext (R.fst_rot ⟨(u, v), hadj⟩).symm rfl)
        simp only [bufRotInvFun, ha_eq, hrot_fin, ↓reduceDIte]
        have hinv : R.rot⁻¹ (R.rot ⟨(u, v), hadj⟩) = ⟨(u, v), hadj⟩ :=
          R.rot.symm_apply_apply ⟨(u, v), hadj⟩
        exact Dart.ext _ _ (Prod.ext rfl
          (congrArg Sum.inl (congrArg (fun z : G.Dart ↦ z.snd) hinv)))
      · simp only [bufRotFun, h, ↓reduceDIte]
        have hne : (⟨(u, v), hadj⟩ : G.Dart).symm.fst ≠ u :=
          (show G.Adj u v from hadj).ne.symm
        simp only [bufRotInvFun, hne, ↓reduceDIte]
        exact Dart.ext _ _ rfl
    · by_cases hs : d₂.1.snd = u
      · simp only [bufRotFun, hs, ↓reduceDIte]
        have hf : (infFacePerm R d₂).1.fst = u := (R.fst_facePerm d₂.1).trans hs
        simp only [bufRotInvFun, hf, ↓reduceDIte]
        exact Dart.ext _ _
          (Prod.ext rfl (congrArg Sum.inr ((infFacePerm R).symm_apply_apply d₂)))
      · have hf : d₂.1.fst = u := hadj.resolve_right hs
        simp only [bufRotFun, hs, ↓reduceDIte]
        have hd_eq : (⟨(u, d₂.1.snd), hf ▸ d₂.1.adj⟩ : G.Dart) = d₂.1 :=
          Dart.ext _ _ (Prod.ext hf.symm rfl)
        simp only [bufRotInvFun, hd_eq, d₂.2, ↓reduceDIte]
    · by_cases hs : d₁.1.snd = v
      · simp only [bufRotFun, hs, ↓reduceDIte]
        have hne : d₁.1.snd ≠ d₁.1.fst := d₁.1.adj.ne.symm
        simp only [bufRotInvFun, hne, ↓reduceDIte]
        exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl hs))
      · have hf : d₁.1.fst = v := hadj.resolve_right hs
        simp only [bufRotFun, hs, ↓reduceDIte]
        have hne : infFacePerm R d₁ ≠ (infFacePerm R)⁻¹ d₁ := infFacePerm_ne_inv R d₁
        simp only [bufRotInvFun, hne, ↓reduceDIte]
        exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl hf))
    · by_cases h1 : infFacePerm R d₁ = d₂
      · simp only [bufRotFun, h1, ↓reduceDIte]
        simp only [bufRotInvFun, ↓reduceDIte]
        exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr h1))
      · have h2 : infFacePerm R d₂ = d₁ := hadj.resolve_left h1
        simp only [bufRotFun, h1, ↓reduceDIte]
        simp only [bufRotInvFun, ↓reduceDIte]
        have hinv : (infFacePerm R)⁻¹ d₁ = d₂ := by
          rw [← h2]; exact (infFacePerm R).symm_apply_apply d₂
        exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr hinv))
  right_inv d := by
    classical
    rcases d with ⟨⟨u | d₁, v | d₂⟩, hadj⟩
    · by_cases h : R.HasFiniteFace (⟨(u, v), hadj⟩ : G.Dart)
      · simp only [bufRotInvFun, h, ↓reduceDIte]
        have hfin : R.HasFiniteFace (R.rot⁻¹ ⟨(u, v), hadj⟩).symm :=
          (R.hasFiniteFace_rot_inv_symm_iff ⟨(u, v), hadj⟩).mpr h
        have hb_eq : (⟨(u, (R.rot⁻¹ ⟨(u, v), hadj⟩).snd),
            Eq.subst (motive := fun x ↦ G.Adj x (R.rot⁻¹ ⟨(u, v), hadj⟩).snd)
              (R.fst_rot_inv ⟨(u, v), hadj⟩) (R.rot⁻¹ ⟨(u, v), hadj⟩).adj⟩ : G.Dart) =
            R.rot⁻¹ ⟨(u, v), hadj⟩ :=
          Dart.ext _ _ (Prod.ext (R.fst_rot_inv ⟨(u, v), hadj⟩).symm rfl)
        simp only [bufRotFun, hb_eq, hfin, ↓reduceDIte]
        have happ : R.rot (R.rot⁻¹ ⟨(u, v), hadj⟩) = ⟨(u, v), hadj⟩ :=
          R.rot.apply_symm_apply ⟨(u, v), hadj⟩
        exact Dart.ext _ _ (Prod.ext rfl
          (congrArg Sum.inl (congrArg (fun z : G.Dart ↦ z.snd) happ)))
      · simp only [bufRotInvFun, h, ↓reduceDIte]
        have hne : (⟨(u, v), hadj⟩ : G.Dart).snd ≠ u := (show G.Adj u v from hadj).ne.symm
        simp only [bufRotFun, hne, ↓reduceDIte]
    · by_cases hf : d₂.1.fst = u
      · simp only [bufRotInvFun, hf, ↓reduceDIte]
        have hs : ((infFacePerm R)⁻¹ d₂).1.snd = u := (infFacePerm_inv_snd R d₂).trans hf
        simp only [bufRotFun, hs, ↓reduceDIte]
        exact Dart.ext _ _
          (Prod.ext rfl (congrArg Sum.inr ((infFacePerm R).apply_symm_apply d₂)))
      · have hs : d₂.1.snd = u := hadj.resolve_left hf
        simp only [bufRotInvFun, hf, ↓reduceDIte]
        have hd_eq : (⟨(u, d₂.1.fst), hs ▸ d₂.1.adj.symm⟩ : G.Dart) = d₂.1.symm :=
          Dart.ext _ _ (Prod.ext hs.symm rfl)
        simp only [bufRotFun, hd_eq, Dart.symm_symm, d₂.2, ↓reduceDIte]
    · by_cases hs : d₁.1.snd = v
      · simp only [bufRotInvFun, hs, ↓reduceDIte]
        simp only [bufRotFun, ↓reduceDIte]
        exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl hs))
      · have hf : d₁.1.fst = v := hadj.resolve_right hs
        simp only [bufRotInvFun, hs, ↓reduceDIte]
        simp only [bufRotFun, ↓reduceDIte]
        exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl hf))
    · by_cases h1 : infFacePerm R d₁ = d₂
      · simp only [bufRotInvFun, h1, ↓reduceDIte]
        have hne : infFacePerm R d₁ ≠ (infFacePerm R)⁻¹ d₁ := infFacePerm_ne_inv R d₁
        simp only [bufRotFun, hne, ↓reduceDIte]
        exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr h1))
      · have h2 : infFacePerm R d₂ = d₁ := hadj.resolve_left h1
        simp only [bufRotInvFun, h1, ↓reduceDIte]
        have hne : d₁.1.snd ≠ d₁.1.fst := d₁.1.adj.ne.symm
        simp only [bufRotFun, hne, ↓reduceDIte]
        have hinv : (infFacePerm R)⁻¹ d₁ = d₂ := by
          rw [← h2]; exact (infFacePerm R).symm_apply_apply d₂
        exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr hinv))

/-- Rotation scheme on `bufGraph G R`. -/
noncomputable def bufRotScheme {G : SimpleGraph V} (R : G.RotationScheme) :
    (bufGraph G R).RotationScheme where
  rot := bufRotPerm R
  fst_rot d := by
    classical
    rcases d with ⟨⟨u | d₁, v | d₂⟩, hadj⟩ <;>
      simp only [bufRotPerm, Equiv.coe_fn_mk, bufRotFun]
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
  sameCycle_of_fst_eq {x y} hfst := by
    classical
    let ρ := bufRotPerm R
    have hρ1 : ∀ z, (ρ ^ (1 : ℤ)) z = bufRotFun R z := fun _ ↦ rfl
    have hρ2 : ∀ z, (ρ ^ (2 : ℤ)) z = bufRotFun R (bufRotFun R z) := fun z ↦ by
      rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply]; rfl
    have hρ3 : ∀ z, (ρ ^ (3 : ℤ)) z =
        bufRotFun R (bufRotFun R (bufRotFun R z)) := fun z ↦ by
      rw [show (3 : ℤ) = 1 + 2 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply, hρ2]; rfl
    rcases hx : x.fst with u | d₁
    · -- At `.inl u`: lift `R.rot` via 1-step (finite) or 3-step (infinite) transitions.
      let liftDart (a : G.Dart) : (bufGraph G R).Dart := ⟨(.inl a.fst, .inl a.snd), a.adj⟩
      have hstep_lift : ∀ a : G.Dart, ρ.SameCycle (liftDart a) (liftDart (R.rot a)) := by
        intro a
        by_cases h : R.HasFiniteFace a.symm
        · refine ⟨1, ?_⟩
          rw [hρ1]
          simp only [bufRotFun, liftDart, h, ↓reduceDIte]
          exact Dart.ext _ _ (Prod.ext (congrArg Sum.inl (R.fst_rot a).symm) rfl)
        · refine ⟨3, ?_⟩
          rw [hρ3]
          have h1 : bufRotFun R (liftDart a) =
              ⟨(.inl a.fst, .inr ⟨a.symm, h⟩), Or.inr rfl⟩ := by
            simp only [bufRotFun, liftDart, h, ↓reduceDIte]
          have h2 : bufRotFun R ⟨(.inl a.fst, .inr ⟨a.symm, h⟩), Or.inr rfl⟩ =
              ⟨(.inl a.fst, .inr (infFacePerm R ⟨a.symm, h⟩)),
                Or.inl (R.fst_facePerm a.symm)⟩ := by
            have heq : a.symm.snd = a.fst := rfl
            simp only [bufRotFun, heq, ↓reduceDIte]
          have hfp : (infFacePerm R ⟨a.symm, h⟩).1 = R.rot a := by
            simp [RotationScheme.facePerm_apply]
          have hne : (infFacePerm R ⟨a.symm, h⟩).1.snd ≠ a.fst := by
            rw [hfp]; exact (R.fst_rot a ▸ (R.rot a).adj.ne).symm
          have h3 : bufRotFun R ⟨(.inl a.fst, .inr (infFacePerm R ⟨a.symm, h⟩)),
              Or.inl (R.fst_facePerm a.symm)⟩ = liftDart (R.rot a) := by
            simp only [bufRotFun, hne, ↓reduceDIte]
            apply Dart.ext; apply Prod.ext
            · exact congrArg Sum.inl (R.fst_rot a).symm
            · exact congrArg Sum.inl (congrArg (fun z : G.Dart ↦ z.snd) hfp)
          rw [h1, h2, h3]
      have hsc_lift : ∀ a b : G.Dart, R.rot.SameCycle a b →
          ρ.SameCycle (liftDart a) (liftDart b) := by
        intro a b ⟨k, hk⟩
        subst hk
        induction k using Int.induction_on with
        | zero => exact Equiv.Perm.SameCycle.rfl
        | succ n ih =>
          rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          exact ih.trans (hstep_lift _)
        | pred n ih =>
          have hback := hstep_lift ((R.rot ^ (-(n : ℤ) - 1)) a)
          have hrew : R.rot ((R.rot ^ (-(n : ℤ) - 1)) a) = (R.rot ^ (-(n : ℤ))) a := by
            change (R.rot ^ (1 : ℤ) * R.rot ^ (-(n : ℤ) - 1)) a = _
            rw [← zpow_add]; congr 2; omega
          rw [hrew] at hback
          exact ih.trans hback.symm
      have hto_old : ∀ z : (bufGraph G R).Dart, z.fst = .inl u →
          ∃ a : G.Dart, a.fst = u ∧ ρ.SameCycle z (liftDart a) := by
        rintro ⟨⟨u' | d', v' | d''⟩, hadj⟩ hz
        · have hu : u' = u := Sum.inl.inj hz; subst hu
          exact ⟨⟨(u', v'), hadj⟩, rfl, Equiv.Perm.SameCycle.rfl⟩
        · have hu : u' = u := Sum.inl.inj hz; subst hu
          by_cases hs : d''.1.snd = u'
          · let d_next := infFacePerm R d''
            have hstep1 : bufRotFun R ⟨(.inl u', .inr d''), hadj⟩ =
                ⟨(.inl u', .inr d_next), Or.inl ((R.fst_facePerm d''.1).trans hs)⟩ := by
              simp only [bufRotFun, hs, ↓reduceDIte, d_next]
            have hne : d_next.1.snd ≠ u' := by
              have hf : d_next.1.fst = u' := (R.fst_facePerm d''.1).trans hs
              exact (hf ▸ d_next.1.adj.ne).symm
            have hstep2 : bufRotFun R ⟨(.inl u', .inr d_next),
                Or.inl ((R.fst_facePerm d''.1).trans hs)⟩ = liftDart d_next.1 := by
              simp only [bufRotFun, hne, ↓reduceDIte]
              exact Dart.ext _ _ (Prod.ext
                (congrArg Sum.inl ((R.fst_facePerm d''.1).trans hs).symm) rfl)
            refine ⟨d_next.1, (R.fst_facePerm d''.1).trans hs, ⟨2, ?_⟩⟩
            rw [hρ2, hstep1, hstep2]
          · have hf : d''.1.fst = u' := hadj.resolve_right hs
            refine ⟨d''.1, hf, ⟨1, ?_⟩⟩
            rw [hρ1]
            simp only [bufRotFun, hs, ↓reduceDIte]
            exact Dart.ext _ _ (Prod.ext (congrArg Sum.inl hf.symm) rfl)
        · exact (Sum.inr_ne_inl hz).elim
        · exact (Sum.inr_ne_inl hz).elim
      obtain ⟨a, ha, hxa⟩ := hto_old x hx
      obtain ⟨b, hb, hyb⟩ := hto_old y (hfst.symm.trans hx)
      exact (hxa.trans (hsc_lift a b (R.sameCycle_of_fst_eq (ha.trans hb.symm)))).trans hyb.symm
    · -- At `.inr d₁`: explicit 4-cycle reaching `d₀`.
      let d₀ : (bufGraph G R).Dart := ⟨(.inr d₁, .inr (infFacePerm R d₁)), Or.inl rfl⟩
      have h1 : bufRotFun R d₀ = ⟨(.inr d₁, .inl d₁.1.snd), Or.inr rfl⟩ := by
        simp only [bufRotFun, d₀, ↓reduceDIte]
      have h2 : bufRotFun R ⟨(.inr d₁, .inl d₁.1.snd), Or.inr rfl⟩ =
          ⟨(.inr d₁, .inl d₁.1.fst), Or.inl rfl⟩ := by
        simp only [bufRotFun, ↓reduceDIte]
      have h3 : bufRotFun R ⟨(.inr d₁, .inl d₁.1.fst), Or.inl rfl⟩ =
          ⟨(.inr d₁, .inr ((infFacePerm R)⁻¹ d₁)),
            Or.inr ((infFacePerm R).apply_symm_apply d₁)⟩ := by
        have hne : d₁.1.snd ≠ d₁.1.fst := d₁.1.adj.ne.symm
        simp only [bufRotFun, hne, ↓reduceDIte]
      have h4 : bufRotFun R ⟨(.inr d₁, .inr ((infFacePerm R)⁻¹ d₁)),
          Or.inr ((infFacePerm R).apply_symm_apply d₁)⟩ = d₀ := by
        have hne : infFacePerm R d₁ ≠ (infFacePerm R)⁻¹ d₁ := infFacePerm_ne_inv R d₁
        simp only [bufRotFun, hne, ↓reduceDIte, d₀]
      have hto_d0 : ∀ z : (bufGraph G R).Dart, z.fst = .inr d₁ → ρ.SameCycle z d₀ := by
        rintro ⟨⟨u' | d', v' | d''⟩, hadj⟩ hz
        · exact (Sum.inl_ne_inr hz).elim
        · exact (Sum.inl_ne_inr hz).elim
        · have hd : d' = d₁ := Sum.inr.inj hz; subst hd
          rcases hadj with rfl | rfl
          · exact ⟨2, by rw [hρ2, h3, h4]⟩
          · exact ⟨3, by rw [hρ3, h2, h3, h4]⟩
        · have hd : d' = d₁ := Sum.inr.inj hz; subst hd
          rcases hadj with rfl | hback
          · exact Equiv.Perm.SameCycle.rfl
          · have hinv : d'' = (infFacePerm R)⁻¹ d' := by
              rw [← hback]; exact ((infFacePerm R).symm_apply_apply d'').symm
            subst hinv
            exact ⟨1, by rw [hρ1, h4]⟩
      exact (hto_d0 x hx).trans (hto_d0 y (hfst.symm.trans hx)).symm

/-- Exact evaluation of `bufRotScheme.rot` on old darts `(.inl u → .inl v)` with finite face. -/
lemma bufRotScheme_rot_inl_inl_fin {G : SimpleGraph V} (R : G.RotationScheme)
    (a : G.Dart) (h : R.HasFiniteFace a.symm) :
    (bufRotScheme R).rot ⟨(.inl a.fst, .inl a.snd), a.adj⟩ =
      ⟨(.inl (R.rot a).fst, .inl (R.rot a).snd), (R.rot a).adj⟩ := by
  classical
  simp only [bufRotScheme, bufRotPerm, Equiv.coe_fn_mk, bufRotFun, h, ↓reduceDIte]
  exact Dart.ext _ _ (Prod.ext (congrArg Sum.inl (R.fst_rot a).symm) rfl)

/-- Exact evaluation of `bufRotScheme.rot` on old darts `(.inl u → .inl v)` with infinite face. -/
lemma bufRotScheme_rot_inl_inl_inf {G : SimpleGraph V} (R : G.RotationScheme)
    (a : G.Dart) (h : ¬ R.HasFiniteFace a.symm) :
    (bufRotScheme R).rot ⟨(.inl a.fst, .inl a.snd), a.adj⟩ =
      ⟨(.inl a.fst, .inr ⟨a.symm, h⟩), Or.inr rfl⟩ := by
  classical
  simp only [bufRotScheme, bufRotPerm, Equiv.coe_fn_mk, bufRotFun, h, ↓reduceDIte]

/-- Exact evaluation of `bufRotScheme.rot` on `(.inl d.1.snd → .inr d)`. -/
lemma bufRotScheme_rot_inl_inr_snd {G : SimpleGraph V} (R : G.RotationScheme) (d : InfDart R) :
    (bufRotScheme R).rot ⟨(.inl d.1.snd, .inr d), Or.inr rfl⟩ =
      ⟨(.inl d.1.snd, .inr (infFacePerm R d)), Or.inl (R.fst_facePerm d.1)⟩ := by
  classical
  simp only [bufRotScheme, bufRotPerm, Equiv.coe_fn_mk, bufRotFun, ↓reduceDIte]

/-- Exact evaluation of `bufRotScheme.rot` on `(.inl d.1.fst → .inr d)`. -/
lemma bufRotScheme_rot_inl_inr_fst {G : SimpleGraph V} (R : G.RotationScheme) (d : InfDart R) :
    (bufRotScheme R).rot ⟨(.inl d.1.fst, .inr d), Or.inl rfl⟩ =
      ⟨(.inl d.1.fst, .inl d.1.snd), d.1.adj⟩ := by
  classical
  have hne : d.1.snd ≠ d.1.fst := d.1.adj.ne.symm
  simp only [bufRotScheme, bufRotPerm, Equiv.coe_fn_mk, bufRotFun, hne, ↓reduceDIte]

/-- Exact 4-cycle of `bufRotScheme.rot` at a rim vertex `.inr d`. -/
lemma bufRotScheme_rot_inr_cycle {G : SimpleGraph V} (R : G.RotationScheme) (d : InfDart R) :
    (bufRotScheme R).rot ⟨(.inr d, .inr (infFacePerm R d)), Or.inl rfl⟩ =
      ⟨(.inr d, .inl d.1.snd), Or.inr rfl⟩ ∧
    (bufRotScheme R).rot ⟨(.inr d, .inl d.1.snd), Or.inr rfl⟩ =
      ⟨(.inr d, .inl d.1.fst), Or.inl rfl⟩ ∧
    (bufRotScheme R).rot ⟨(.inr d, .inl d.1.fst), Or.inl rfl⟩ =
      ⟨(.inr d, .inr ((infFacePerm R)⁻¹ d)), Or.inr ((infFacePerm R).apply_symm_apply d)⟩ ∧
    (bufRotScheme R).rot ⟨(.inr d, .inr ((infFacePerm R)⁻¹ d)),
        Or.inr ((infFacePerm R).apply_symm_apply d)⟩ =
      ⟨(.inr d, .inr (infFacePerm R d)), Or.inl rfl⟩ := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [bufRotScheme, bufRotPerm, Equiv.coe_fn_mk, bufRotFun, ↓reduceDIte]
  · simp only [bufRotScheme, bufRotPerm, Equiv.coe_fn_mk, bufRotFun, ↓reduceDIte]
  · have hne : d.1.snd ≠ d.1.fst := d.1.adj.ne.symm
    simp only [bufRotScheme, bufRotPerm, Equiv.coe_fn_mk, bufRotFun, hne, ↓reduceDIte]
  · have hne : infFacePerm R d ≠ (infFacePerm R)⁻¹ d := infFacePerm_ne_inv R d
    simp only [bufRotScheme, bufRotPerm, Equiv.coe_fn_mk, bufRotFun, hne, ↓reduceDIte]

/-- Outer rim darts advance along `infFacePerm R` under `(bufRotScheme R).facePerm`. -/
lemma bufRotScheme_facePerm_rim {G : SimpleGraph V} (R : G.RotationScheme) (d : InfDart R) :
    (bufRotScheme R).facePerm ⟨(.inr d, .inr (infFacePerm R d)), Or.inl rfl⟩ =
      ⟨(.inr (infFacePerm R d), .inr (infFacePerm R (infFacePerm R d))), Or.inl rfl⟩ := by
  rw [RotationScheme.facePerm_apply]
  have hsym : (⟨(.inr d, .inr (infFacePerm R d)), Or.inl rfl⟩ : (bufGraph G R).Dart).symm =
      ⟨(.inr (infFacePerm R d), .inr ((infFacePerm R)⁻¹ (infFacePerm R d))),
        Or.inr ((infFacePerm R).apply_symm_apply (infFacePerm R d))⟩ :=
    Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr ((infFacePerm R).symm_apply_apply d).symm))
  rw [hsym]
  exact (bufRotScheme_rot_inr_cycle R (infFacePerm R d)).2.2.2

/-- Every non-rim dart of `bufGraph G R` has a finite face under `bufRotScheme R`:
- old finite-face darts keep their finite face cycle;
- old infinite-face darts and their triangle darts form 3-cycles;
- corner darts between `d` and `infFacePerm R d` form 3-cycles. -/
lemma bufRotScheme_hasFiniteFace_of_not_rim {G : SimpleGraph V} (R : G.RotationScheme)
    (d : (bufGraph G R).Dart)
    (hnot : ∀ e : InfDart R, d ≠ ⟨(.inr e, .inr (infFacePerm R e)), Or.inl rfl⟩) :
    (bufRotScheme R).HasFiniteFace d := by
  classical
  rcases d with ⟨⟨u | d₁, v | d₂⟩, hadj⟩
  · let a : G.Dart := ⟨(u, v), hadj⟩
    by_cases hfin : R.HasFiniteFace a
    · obtain ⟨n, hn, hfix⟩ := hfin
      have hpow : ∀ k : ℕ, ((bufRotScheme R).facePerm ^ k)
          ⟨(.inl a.fst, .inl a.snd), a.adj⟩ =
          ⟨(.inl ((R.facePerm ^ k) a).fst, .inl ((R.facePerm ^ k) a).snd),
            ((R.facePerm ^ k) a).adj⟩ := fun k ↦ by
        induction k with
        | zero => rfl
        | succ j ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, RotationScheme.facePerm_apply]
          have hfinj : R.HasFiniteFace ((R.facePerm ^ j) a) :=
            (R.hasFiniteFace_sameCycle ⟨(j : ℤ), rfl⟩).mp ⟨n, hn, hfix⟩
          have hsym_eq : (⟨(.inl ((R.facePerm ^ j) a).fst, .inl ((R.facePerm ^ j) a).snd),
              ((R.facePerm ^ j) a).adj⟩ : (bufGraph G R).Dart).symm =
              ⟨(.inl ((R.facePerm ^ j) a).symm.fst, .inl ((R.facePerm ^ j) a).symm.snd),
                ((R.facePerm ^ j) a).symm.adj⟩ := rfl
          rw [hsym_eq, bufRotScheme_rot_inl_inl_fin R _ (by simpa using hfinj)]
          apply Dart.ext; apply Prod.ext <;>
            simp [pow_succ', Equiv.Perm.mul_apply, RotationScheme.facePerm_apply]
      refine ⟨n, hn, ?_⟩
      change ((bufRotScheme R).facePerm ^ n) ⟨(.inl a.fst, .inl a.snd), a.adj⟩ = _
      rw [hpow n, hfix]
    · -- Triangle on `a` and `⟨a, hfin⟩`.
      let e : InfDart R := ⟨a, hfin⟩
      have s1 : (bufRotScheme R).facePerm ⟨(.inl a.fst, .inl a.snd), a.adj⟩ =
          ⟨(.inl a.snd, .inr e), Or.inr rfl⟩ := by
        rw [RotationScheme.facePerm_apply]
        exact bufRotScheme_rot_inl_inl_inf R a.symm (by simpa using hfin)
      have s2 : (bufRotScheme R).facePerm ⟨(.inl a.snd, .inr e), Or.inr rfl⟩ =
          ⟨(.inr e, .inl a.fst), Or.inl rfl⟩ := by
        rw [RotationScheme.facePerm_apply]
        exact (bufRotScheme_rot_inr_cycle R e).2.1
      have s3 : (bufRotScheme R).facePerm ⟨(.inr e, .inl a.fst), Or.inl rfl⟩ =
          ⟨(.inl a.fst, .inl a.snd), a.adj⟩ := by
        rw [RotationScheme.facePerm_apply]
        exact bufRotScheme_rot_inl_inr_fst R e
      refine ⟨3, by decide, ?_⟩
      change (bufRotScheme R).facePerm ((bufRotScheme R).facePerm ((bufRotScheme R).facePerm _)) = _
      rw [s1, s2, s3]
  · rcases hadj with rfl | rfl
    · -- Corner triangle involving `d_prev := (infFacePerm R)⁻¹ d₂` and `d₂`.
      let d_prev := (infFacePerm R)⁻¹ d₂
      have hdp : infFacePerm R d_prev = d₂ := (infFacePerm R).apply_symm_apply d₂
      have hsnd : d_prev.1.snd = d₂.1.fst := infFacePerm_inv_snd R d₂
      have s1 : (bufRotScheme R).facePerm ⟨(.inl d₂.1.fst, .inr d₂), Or.inl rfl⟩ =
          ⟨(.inr d₂, .inr d_prev), Or.inr hdp⟩ := by
        rw [RotationScheme.facePerm_apply]
        exact (bufRotScheme_rot_inr_cycle R d₂).2.2.1
      have s2 : (bufRotScheme R).facePerm ⟨(.inr d₂, .inr d_prev), Or.inr hdp⟩ =
          ⟨(.inr d_prev, .inl d_prev.1.snd), Or.inr rfl⟩ := by
        rw [RotationScheme.facePerm_apply]
        have hsym : (⟨(.inr d₂, .inr d_prev), Or.inr hdp⟩ : (bufGraph G R).Dart).symm =
            ⟨(.inr d_prev, .inr (infFacePerm R d_prev)), Or.inl rfl⟩ :=
          Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr hdp.symm))
        rw [hsym]
        exact (bufRotScheme_rot_inr_cycle R d_prev).1
      have s3 : (bufRotScheme R).facePerm ⟨(.inr d_prev, .inl d_prev.1.snd), Or.inr rfl⟩ =
          ⟨(.inl d₂.1.fst, .inr d₂), Or.inl rfl⟩ := by
        rw [RotationScheme.facePerm_apply]
        have hr := bufRotScheme_rot_inl_inr_snd R d_prev
        exact hr.trans (Dart.ext _ _ (Prod.ext (congrArg Sum.inl hsnd) (congrArg Sum.inr hdp)))
      refine ⟨3, by decide, ?_⟩
      change (bufRotScheme R).facePerm ((bufRotScheme R).facePerm ((bufRotScheme R).facePerm _)) = _
      rw [s1, s2, s3]
    · -- Edge triangle at `(.inl d₂.1.snd → .inr d₂)`.
      have s1 : (bufRotScheme R).facePerm ⟨(.inl d₂.1.snd, .inr d₂), Or.inr rfl⟩ =
          ⟨(.inr d₂, .inl d₂.1.fst), Or.inl rfl⟩ := by
        rw [RotationScheme.facePerm_apply]
        exact (bufRotScheme_rot_inr_cycle R d₂).2.1
      have s2 : (bufRotScheme R).facePerm ⟨(.inr d₂, .inl d₂.1.fst), Or.inl rfl⟩ =
          ⟨(.inl d₂.1.fst, .inl d₂.1.snd), d₂.1.adj⟩ := by
        rw [RotationScheme.facePerm_apply]
        exact bufRotScheme_rot_inl_inr_fst R d₂
      have s3 : (bufRotScheme R).facePerm ⟨(.inl d₂.1.fst, .inl d₂.1.snd), d₂.1.adj⟩ =
          ⟨(.inl d₂.1.snd, .inr d₂), Or.inr rfl⟩ := by
        rw [RotationScheme.facePerm_apply]
        exact bufRotScheme_rot_inl_inl_inf R d₂.1.symm (by simpa using d₂.2)
      refine ⟨3, by decide, ?_⟩
      change (bufRotScheme R).facePerm ((bufRotScheme R).facePerm ((bufRotScheme R).facePerm _)) = _
      rw [s1, s2, s3]
  · rcases hadj with rfl | rfl
    · -- Edge triangle at `(.inr d₁ → .inl d₁.1.fst)`.
      have s1 : (bufRotScheme R).facePerm ⟨(.inr d₁, .inl d₁.1.fst), Or.inl rfl⟩ =
          ⟨(.inl d₁.1.fst, .inl d₁.1.snd), d₁.1.adj⟩ := by
        rw [RotationScheme.facePerm_apply]
        exact bufRotScheme_rot_inl_inr_fst R d₁
      have s2 : (bufRotScheme R).facePerm ⟨(.inl d₁.1.fst, .inl d₁.1.snd), d₁.1.adj⟩ =
          ⟨(.inl d₁.1.snd, .inr d₁), Or.inr rfl⟩ := by
        rw [RotationScheme.facePerm_apply]
        exact bufRotScheme_rot_inl_inl_inf R d₁.1.symm (by simpa using d₁.2)
      have s3 : (bufRotScheme R).facePerm ⟨(.inl d₁.1.snd, .inr d₁), Or.inr rfl⟩ =
          ⟨(.inr d₁, .inl d₁.1.fst), Or.inl rfl⟩ := by
        rw [RotationScheme.facePerm_apply]
        exact (bufRotScheme_rot_inr_cycle R d₁).2.1
      refine ⟨3, by decide, ?_⟩
      change (bufRotScheme R).facePerm ((bufRotScheme R).facePerm ((bufRotScheme R).facePerm _)) = _
      rw [s1, s2, s3]
    · -- Corner triangle at `(.inr d₁ → .inl d₁.1.snd)`.
      let d_next := infFacePerm R d₁
      have s1 : (bufRotScheme R).facePerm ⟨(.inr d₁, .inl d₁.1.snd), Or.inr rfl⟩ =
          ⟨(.inl d₁.1.snd, .inr d_next), Or.inl (R.fst_facePerm d₁.1)⟩ := by
        rw [RotationScheme.facePerm_apply]
        exact bufRotScheme_rot_inl_inr_snd R d₁
      have s2 : (bufRotScheme R).facePerm
          ⟨(.inl d₁.1.snd, .inr d_next), Or.inl (R.fst_facePerm d₁.1)⟩ =
          ⟨(.inr d_next, .inr d₁), Or.inr rfl⟩ := by
        rw [RotationScheme.facePerm_apply]
        have hsym : (⟨(.inl d₁.1.snd, .inr d_next),
            Or.inl (R.fst_facePerm d₁.1)⟩ : (bufGraph G R).Dart).symm =
            ⟨(.inr d_next, .inl d_next.1.fst), Or.inl rfl⟩ :=
          Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (R.fst_facePerm d₁.1).symm))
        rw [hsym]
        have hr := (bufRotScheme_rot_inr_cycle R d_next).2.2.1
        exact hr.trans (Dart.ext _ _
          (Prod.ext rfl (congrArg Sum.inr ((infFacePerm R).symm_apply_apply d₁))))
      have s3 : (bufRotScheme R).facePerm ⟨(.inr d_next, .inr d₁), Or.inr rfl⟩ =
          ⟨(.inr d₁, .inl d₁.1.snd), Or.inr rfl⟩ := by
        rw [RotationScheme.facePerm_apply]
        exact (bufRotScheme_rot_inr_cycle R d₁).1
      refine ⟨3, by decide, ?_⟩
      change (bufRotScheme R).facePerm ((bufRotScheme R).facePerm ((bufRotScheme R).facePerm _)) = _
      rw [s1, s2, s3]
  · rcases hadj with rfl | rfl
    · exact (hnot d₁ rfl).elim
    · -- Corner triangle at `(.inr (infFacePerm R d₂) → .inr d₂)`.
      let d_next := infFacePerm R d₂
      have s1 : (bufRotScheme R).facePerm ⟨(.inr d_next, .inr d₂), Or.inr rfl⟩ =
          ⟨(.inr d₂, .inl d₂.1.snd), Or.inr rfl⟩ := by
        rw [RotationScheme.facePerm_apply]
        exact (bufRotScheme_rot_inr_cycle R d₂).1
      have s2 : (bufRotScheme R).facePerm ⟨(.inr d₂, .inl d₂.1.snd), Or.inr rfl⟩ =
          ⟨(.inl d₂.1.snd, .inr d_next), Or.inl (R.fst_facePerm d₂.1)⟩ := by
        rw [RotationScheme.facePerm_apply]
        exact bufRotScheme_rot_inl_inr_snd R d₂
      have s3 : (bufRotScheme R).facePerm
          ⟨(.inl d₂.1.snd, .inr d_next), Or.inl (R.fst_facePerm d₂.1)⟩ =
          ⟨(.inr d_next, .inr d₂), Or.inr rfl⟩ := by
        rw [RotationScheme.facePerm_apply]
        have hsym : (⟨(.inl d₂.1.snd, .inr d_next),
            Or.inl (R.fst_facePerm d₂.1)⟩ : (bufGraph G R).Dart).symm =
            ⟨(.inr d_next, .inl d_next.1.fst), Or.inl rfl⟩ :=
          Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (R.fst_facePerm d₂.1).symm))
        rw [hsym]
        have hr := (bufRotScheme_rot_inr_cycle R d_next).2.2.1
        exact hr.trans (Dart.ext _ _
          (Prod.ext rfl (congrArg Sum.inr ((infFacePerm R).symm_apply_apply d₂))))
      refine ⟨3, by decide, ?_⟩
      change (bufRotScheme R).facePerm ((bufRotScheme R).facePerm ((bufRotScheme R).facePerm _)) = _
      rw [s1, s2, s3]

end BufferRotation

end SimpleGraph
