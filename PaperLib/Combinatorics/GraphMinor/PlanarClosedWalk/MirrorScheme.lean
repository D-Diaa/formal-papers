module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.FaceMirror

/-!
# Alternating-Orientation Rotation Scheme on `mirrorGraph G R`

Constructs the alternating-orientation rotation scheme `mirrorRotScheme` on the infinite-face
mirror graph `mirrorGraph G R` and proves that every face of `mirrorRotScheme` is finite.

## Main declarations

* `SimpleGraph.sheetDart`: lift of a `bufGraph G R`-dart to `mirrorGraph G R` on sheet `w`.
* `SimpleGraph.mirrorRotScheme`: alternating-orientation rotation scheme on `mirrorGraph G R`.
* `SimpleGraph.mirrorRotScheme_rot_sheetDart_even`, `SimpleGraph.mirrorRotScheme_rot_sheetDart_odd`,
  `SimpleGraph.mirrorRotScheme_rot_inr_cycle`: explicit rotation formulas on interior and rim darts.
* `SimpleGraph.mirrorRotScheme_hasFiniteFace_all`: every face of `mirrorRotScheme` is finite.
-/

@[expose] public section

namespace SimpleGraph

universe u

section MirrorRotation

variable {V : Type u} {G : SimpleGraph V} {R : G.RotationScheme}

/-- Lift a `bufGraph G R`-dart to `mirrorGraph G R` on sheet `w`. -/
noncomputable def sheetDart (w : RedWord (InfFace G R)) (d : (bufGraph G R).Dart) :
    (mirrorGraph G R).Dart :=
  ⟨(sheetMk G R w d.fst, sheetMk G R w d.snd),
    (mirrorGraph_adj_sheetMk G R w d.fst d.snd).mpr d.adj⟩

@[simp] lemma sheetDart_fst (w : RedWord (InfFace G R)) (d : (bufGraph G R).Dart) :
    (sheetDart w d).fst = sheetMk G R w d.fst := rfl

@[simp] lemma sheetDart_snd (w : RedWord (InfFace G R)) (d : (bufGraph G R).Dart) :
    (sheetDart w d).snd = sheetMk G R w d.snd := rfl

@[simp] lemma sheetDart_symm (w : RedWord (InfFace G R)) (d : (bufGraph G R).Dart) :
    (sheetDart w d).symm = sheetDart w d.symm := rfl

/-- Extract the underlying `bufGraph G R`-dart from a `mirrorGraph G R`-dart starting at
`.inl (w, u)`. -/
def unliftBufDart {w : RedWord (InfFace G R)} {u : V} :
    (y : MirrorV G R) → (mirrorGraph G R).Adj (.inl (w, u)) y → (bufGraph G R).Dart
  | .inl (_, v), h => ⟨(.inl u, .inl v), h.2⟩
  | .inr (_, d), h => ⟨(.inl u, .inr d), h.2⟩

lemma unliftBufDart_fst {w : RedWord (InfFace G R)} {u : V}
    (y : MirrorV G R) (h : (mirrorGraph G R).Adj (.inl (w, u)) y) :
    (unliftBufDart y h).fst = .inl u := by
  cases y <;> rfl

lemma sheetDart_unliftBufDart {w : RedWord (InfFace G R)} {u : V}
    (y : MirrorV G R) (h : (mirrorGraph G R).Adj (.inl (w, u)) y) :
    sheetDart w (unliftBufDart y h) = ⟨(.inl (w, u), y), h⟩ := by
  rcases y with ⟨w', v⟩ | ⟨w_e, d⟩
  · obtain ⟨rfl, _⟩ := h; rfl
  · obtain ⟨hw, _⟩ := h
    apply Dart.ext; apply Prod.ext
    · rfl
    · simp only [sheetDart_snd, unliftBufDart, sheetMk_inr, evenWord_eq_of_eq_or_stepLeft hw]

lemma unliftBufDart_sheetDart (w : RedWord (InfFace G R)) {u : V} (y : BufV G R)
    (h : (bufGraph G R).Adj (.inl u) y) :
    unliftBufDart (sheetMk G R w y) ((mirrorGraph_adj_sheetMk G R w (.inl u) y).mpr h) =
      ⟨(.inl u, y), h⟩ := by
  cases y <;> rfl

/-- Forward rotation map for `mirrorRotScheme`:
- at `.inl (w, u)`: conjugates `(bufRotScheme R).rot` (even `w`) or `(bufRotScheme R).rev.rot`
  (odd `w`) via `sheetDart w`;
- at `.inr (w_e, d)`: explicit 6-cycle
  `next ↦ (w_e, snd) ↦ (w_e, fst) ↦ prev ↦ (w_o, fst) ↦ (w_o, snd) ↦ next`. -/
noncomputable def mirrorRotFun (R : G.RotationScheme) :
    (mirrorGraph G R).Dart → (mirrorGraph G R).Dart
  | ⟨(.inl (w, _), y), hadj⟩ =>
      sheetDart w (@ite _ (Even w.1.length) (Classical.propDecidable _)
        ((bufRotScheme R).rot (unliftBufDart y hadj))
        ((bufRotScheme R).rev.rot (unliftBufDart y hadj)))
  | ⟨(.inr (w_e, d), .inr (_, d')), _⟩ =>
      @ite _ (infFacePerm R d = d') (Classical.propDecidable _)
        ⟨(.inr (w_e, d), .inl (w_e.1, d.1.snd)), ⟨Or.inl rfl, Or.inr rfl⟩⟩
        ⟨(.inr (w_e, d), .inl (stepLeft ⟦d⟧ w_e.1, d.1.fst)), ⟨Or.inr rfl, Or.inl rfl⟩⟩
  | ⟨(.inr (w_e, d), .inl (w, u)), _⟩ =>
      @ite _ (w = w_e.1) (Classical.propDecidable _)
        (@ite _ (d.1.snd = u) (Classical.propDecidable _)
          ⟨(.inr (w_e, d), .inl (w_e.1, d.1.fst)), ⟨Or.inl rfl, Or.inl rfl⟩⟩
          ⟨(.inr (w_e, d), .inr (w_e, (infFacePerm R)⁻¹ d)),
            ⟨rfl, Or.inr ((infFacePerm R).apply_symm_apply d)⟩⟩)
        (@ite _ (d.1.fst = u) (Classical.propDecidable _)
          ⟨(.inr (w_e, d), .inl (stepLeft ⟦d⟧ w_e.1, d.1.snd)),
            ⟨Or.inr rfl, Or.inr rfl⟩⟩
          ⟨(.inr (w_e, d), .inr (w_e, infFacePerm R d)), ⟨rfl, Or.inl rfl⟩⟩)

/-- Inverse rotation map for `mirrorRotScheme`. -/
noncomputable def mirrorRotInvFun (R : G.RotationScheme) :
    (mirrorGraph G R).Dart → (mirrorGraph G R).Dart
  | ⟨(.inl (w, _), y), hadj⟩ =>
      sheetDart w (@ite _ (Even w.1.length) (Classical.propDecidable _)
        ((bufRotScheme R).rot⁻¹ (unliftBufDart y hadj))
        ((bufRotScheme R).rev.rot⁻¹ (unliftBufDart y hadj)))
  | ⟨(.inr (w_e, d), .inr (_, d')), _⟩ =>
      @ite _ (infFacePerm R d = d') (Classical.propDecidable _)
        ⟨(.inr (w_e, d), .inl (stepLeft ⟦d⟧ w_e.1, d.1.snd)), ⟨Or.inr rfl, Or.inr rfl⟩⟩
        ⟨(.inr (w_e, d), .inl (w_e.1, d.1.fst)), ⟨Or.inl rfl, Or.inl rfl⟩⟩
  | ⟨(.inr (w_e, d), .inl (w, u)), _⟩ =>
      @ite _ (w = w_e.1) (Classical.propDecidable _)
        (@ite _ (d.1.snd = u) (Classical.propDecidable _)
          ⟨(.inr (w_e, d), .inr (w_e, infFacePerm R d)), ⟨rfl, Or.inl rfl⟩⟩
          ⟨(.inr (w_e, d), .inl (w_e.1, d.1.snd)), ⟨Or.inl rfl, Or.inr rfl⟩⟩)
        (@ite _ (d.1.fst = u) (Classical.propDecidable _)
          ⟨(.inr (w_e, d), .inr (w_e, (infFacePerm R)⁻¹ d)),
            ⟨rfl, Or.inr ((infFacePerm R).apply_symm_apply d)⟩⟩
          ⟨(.inr (w_e, d), .inl (stepLeft ⟦d⟧ w_e.1, d.1.fst)),
            ⟨Or.inr rfl, Or.inl rfl⟩⟩)

lemma mirrorRotFun_fst (R : G.RotationScheme) (e : (mirrorGraph G R).Dart) :
    (mirrorRotFun R e).fst = e.fst := by
  rcases e with ⟨⟨⟨w, u⟩ | ⟨w_e, d⟩, ⟨w', v⟩ | ⟨w_e', d'⟩⟩, hadj⟩
  · simp only [mirrorRotFun, sheetDart_fst]
    by_cases h : Even w.1.length
    · rw [ite_eq_left h, (bufRotScheme R).fst_rot]; rfl
    · rw [ite_eq_right h, (bufRotScheme R).rev.fst_rot]; rfl
  · simp only [mirrorRotFun, sheetDart_fst]
    by_cases h : Even w.1.length
    · rw [ite_eq_left h, (bufRotScheme R).fst_rot]; rfl
    · rw [ite_eq_right h, (bufRotScheme R).rev.fst_rot]; rfl
  · simp only [mirrorRotFun]
    by_cases hw : w' = w_e.1
    · rw [ite_eq_left hw]; split_ifs <;> rfl
    · rw [ite_eq_right hw]; split_ifs <;> rfl
  · simp only [mirrorRotFun]; split_ifs <;> rfl

lemma mirrorRotFun_left_inv (R : G.RotationScheme) (e : (mirrorGraph G R).Dart) :
    mirrorRotInvFun R (mirrorRotFun R e) = e := by
  rcases e with ⟨⟨⟨w, u⟩ | ⟨w_e, d⟩, y⟩, hadj⟩
  · set b := unliftBufDart y hadj
    have hbfst : b.fst = .inl u := unliftBufDart_fst y hadj
    have h_step : ∀ (c : (bufGraph G R).Dart) (hc : c.fst = .inl u)
        (hc_adj : (bufGraph G R).Adj (.inl u) c.snd),
        unliftBufDart (sheetMk G R w c.snd)
          ((mirrorGraph_adj_sheetMk G R w (.inl u) c.snd).mpr hc_adj) = c := by
      intro c hc hc_adj
      have hcb : c = ⟨(.inl u, c.snd), hc_adj⟩ := Dart.ext _ _ (Prod.ext hc rfl)
      exact (unliftBufDart_sheetDart w c.snd hc_adj).trans hcb.symm
    by_cases he : Even w.1.length
    · let c := (bufRotScheme R).rot b
      have hfst : c.fst = .inl u := ((bufRotScheme R).fst_rot b).trans hbfst
      have hc_adj : (bufGraph G R).Adj (.inl u) c.snd := hfst ▸ c.adj
      have h1 : mirrorRotFun R ⟨(.inl (w, u), y), hadj⟩ =
          ⟨(.inl (w, u), sheetMk G R w c.snd),
            (mirrorGraph_adj_sheetMk G R w (.inl u) c.snd).mpr hc_adj⟩ := by
        simp only [mirrorRotFun, ite_eq_left he]
        exact Dart.ext _ _ (Prod.ext
          ((sheetDart_fst w c).trans (congrArg (sheetMk G R w) hfst)) rfl)
      rw [h1]
      dsimp only [mirrorRotInvFun]
      rw [ite_eq_left he, h_step c hfst hc_adj]
      simp only [c, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      exact sheetDart_unliftBufDart y hadj
    · let c := (bufRotScheme R).rev.rot b
      have hfst : c.fst = .inl u := ((bufRotScheme R).rev.fst_rot b).trans hbfst
      have hc_adj : (bufGraph G R).Adj (.inl u) c.snd := hfst ▸ c.adj
      have h1 : mirrorRotFun R ⟨(.inl (w, u), y), hadj⟩ =
          ⟨(.inl (w, u), sheetMk G R w c.snd),
            (mirrorGraph_adj_sheetMk G R w (.inl u) c.snd).mpr hc_adj⟩ := by
        simp only [mirrorRotFun, ite_eq_right he]
        exact Dart.ext _ _ (Prod.ext
          ((sheetDart_fst w c).trans (congrArg (sheetMk G R w) hfst)) rfl)
      rw [h1]
      dsimp only [mirrorRotInvFun]
      rw [ite_eq_right he, h_step c hfst hc_adj]
      simp only [c, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      exact sheetDart_unliftBufDart y hadj
  · rcases y with ⟨w, u⟩ | ⟨w_e', d'⟩
    · dsimp only [mirrorRotFun]
      by_cases hw : w = w_e.1
      · rw [ite_eq_left hw]
        by_cases hs : d.1.snd = u
        · rw [ite_eq_left hs]
          dsimp only [mirrorRotInvFun]
          rw [ite_eq_left rfl, ite_eq_right d.1.adj.ne.symm]
          exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (Prod.ext hw.symm hs)))
        · have hf : d.1.fst = u := hadj.2.resolve_right hs
          rw [ite_eq_right hs]
          dsimp only [mirrorRotInvFun]
          rw [ite_eq_right (infFacePerm_ne_inv R d)]
          exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (Prod.ext hw.symm hf)))
      · have hwo : w = stepLeft ⟦d⟧ w_e.1 := hadj.1.resolve_left hw
        have hne_o : stepLeft ⟦d⟧ w_e.1 ≠ w_e.1 := stepLeft_ne_self ⟦d⟧ w_e.1
        rw [ite_eq_right hw]
        by_cases hf : d.1.fst = u
        · rw [ite_eq_left hf]
          dsimp only [mirrorRotInvFun]
          rw [ite_eq_right hne_o, ite_eq_right d.1.adj.ne]
          exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (Prod.ext hwo.symm hf)))
        · have hs : d.1.snd = u := hadj.2.resolve_left hf
          rw [ite_eq_right hf]
          dsimp only [mirrorRotInvFun]
          rw [ite_eq_left rfl]
          exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (Prod.ext hwo.symm hs)))
    · obtain ⟨hwe, hd'⟩ := hadj
      subst hwe
      dsimp only [mirrorRotFun]
      by_cases hn : infFacePerm R d = d'
      · rw [ite_eq_left hn]
        dsimp only [mirrorRotInvFun]
        rw [ite_eq_left rfl, ite_eq_left rfl]
        exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (Prod.ext rfl hn)))
      · have hp : d' = (infFacePerm R)⁻¹ d := by
          have h := hd'.resolve_left hn
          rw [← h, Equiv.Perm.inv_def, (infFacePerm R).symm_apply_apply]
        have hne_o : stepLeft ⟦d⟧ w_e.1 ≠ w_e.1 := stepLeft_ne_self ⟦d⟧ w_e.1
        rw [ite_eq_right hn]
        dsimp only [mirrorRotInvFun]
        rw [ite_eq_right hne_o, ite_eq_left rfl]
        exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (Prod.ext rfl hp.symm)))

lemma mirrorRotFun_right_inv (R : G.RotationScheme) (e : (mirrorGraph G R).Dart) :
    mirrorRotFun R (mirrorRotInvFun R e) = e := by
  rcases e with ⟨⟨⟨w, u⟩ | ⟨w_e, d⟩, y⟩, hadj⟩
  · set b := unliftBufDart y hadj
    have hbfst : b.fst = .inl u := unliftBufDart_fst y hadj
    have h_step : ∀ (c : (bufGraph G R).Dart) (hc : c.fst = .inl u)
        (hc_adj : (bufGraph G R).Adj (.inl u) c.snd),
        unliftBufDart (sheetMk G R w c.snd)
          ((mirrorGraph_adj_sheetMk G R w (.inl u) c.snd).mpr hc_adj) = c := by
      intro c hc hc_adj
      have hcb : c = ⟨(.inl u, c.snd), hc_adj⟩ := Dart.ext _ _ (Prod.ext hc rfl)
      exact (unliftBufDart_sheetDart w c.snd hc_adj).trans hcb.symm
    by_cases he : Even w.1.length
    · let c := (bufRotScheme R).rot⁻¹ b
      have hfst : c.fst = .inl u := ((bufRotScheme R).rev.fst_rot b).trans hbfst
      have hc_adj : (bufGraph G R).Adj (.inl u) c.snd := hfst ▸ c.adj
      have h1 : mirrorRotInvFun R ⟨(.inl (w, u), y), hadj⟩ =
          ⟨(.inl (w, u), sheetMk G R w c.snd),
            (mirrorGraph_adj_sheetMk G R w (.inl u) c.snd).mpr hc_adj⟩ := by
        simp only [mirrorRotInvFun, ite_eq_left he]
        exact Dart.ext _ _ (Prod.ext
          ((sheetDart_fst w c).trans (congrArg (sheetMk G R w) hfst)) rfl)
      rw [h1]
      dsimp only [mirrorRotFun]
      rw [ite_eq_left he, h_step c hfst hc_adj]
      simp only [c, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact sheetDart_unliftBufDart y hadj
    · let c := (bufRotScheme R).rev.rot⁻¹ b
      have hfst : c.fst = .inl u := ((bufRotScheme R).fst_rot b).trans hbfst
      have hc_adj : (bufGraph G R).Adj (.inl u) c.snd := hfst ▸ c.adj
      have h1 : mirrorRotInvFun R ⟨(.inl (w, u), y), hadj⟩ =
          ⟨(.inl (w, u), sheetMk G R w c.snd),
            (mirrorGraph_adj_sheetMk G R w (.inl u) c.snd).mpr hc_adj⟩ := by
        simp only [mirrorRotInvFun, ite_eq_right he]
        exact Dart.ext _ _ (Prod.ext
          ((sheetDart_fst w c).trans (congrArg (sheetMk G R w) hfst)) rfl)
      rw [h1]
      dsimp only [mirrorRotFun]
      rw [ite_eq_right he, h_step c hfst hc_adj]
      simp only [c, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact sheetDart_unliftBufDart y hadj
  · rcases y with ⟨w, u⟩ | ⟨w_e', d'⟩
    · dsimp only [mirrorRotInvFun]
      by_cases hw : w = w_e.1
      · rw [ite_eq_left hw]
        by_cases hs : d.1.snd = u
        · rw [ite_eq_left hs]
          dsimp only [mirrorRotFun]
          rw [ite_eq_left rfl]
          exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (Prod.ext hw.symm hs)))
        · have hf : d.1.fst = u := hadj.2.resolve_right hs
          rw [ite_eq_right hs]
          dsimp only [mirrorRotFun]
          rw [ite_eq_left rfl, ite_eq_left rfl]
          exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (Prod.ext hw.symm hf)))
      · have hwo : w = stepLeft ⟦d⟧ w_e.1 := hadj.1.resolve_left hw
        have hne_o : stepLeft ⟦d⟧ w_e.1 ≠ w_e.1 := stepLeft_ne_self ⟦d⟧ w_e.1
        rw [ite_eq_right hw]
        by_cases hf : d.1.fst = u
        · rw [ite_eq_left hf]
          dsimp only [mirrorRotFun]
          rw [ite_eq_right (infFacePerm_ne_inv R d)]
          exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (Prod.ext hwo.symm hf)))
        · have hs : d.1.snd = u := hadj.2.resolve_left hf
          rw [ite_eq_right hf]
          dsimp only [mirrorRotFun]
          rw [ite_eq_right hne_o, ite_eq_left rfl]
          exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (Prod.ext hwo.symm hs)))
    · obtain ⟨hwe, hd'⟩ := hadj
      subst hwe
      dsimp only [mirrorRotInvFun]
      by_cases hn : infFacePerm R d = d'
      · have hne_o : stepLeft ⟦d⟧ w_e.1 ≠ w_e.1 := stepLeft_ne_self ⟦d⟧ w_e.1
        rw [ite_eq_left hn]
        dsimp only [mirrorRotFun]
        rw [ite_eq_right hne_o, ite_eq_right d.1.adj.ne]
        exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (Prod.ext rfl hn)))
      · have hp : d' = (infFacePerm R)⁻¹ d := by
          have h := hd'.resolve_left hn
          rw [← h, Equiv.Perm.inv_def, (infFacePerm R).symm_apply_apply]
        rw [ite_eq_right hn]
        dsimp only [mirrorRotFun]
        rw [ite_eq_left rfl, ite_eq_right d.1.adj.ne.symm]
        exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (Prod.ext rfl hp.symm)))

/-- The alternating-orientation rotation scheme on `mirrorGraph G R`. -/
noncomputable def mirrorRotScheme (R : G.RotationScheme) : (mirrorGraph G R).RotationScheme where
  rot :=
    { toFun := mirrorRotFun R
      invFun := mirrorRotInvFun R
      left_inv := mirrorRotFun_left_inv R
      right_inv := mirrorRotFun_right_inv R }
  fst_rot := mirrorRotFun_fst R
  sameCycle_of_fst_eq := by
    intro d₁ d₂ hfst
    let ρ : Equiv.Perm (mirrorGraph G R).Dart :=
      { toFun := mirrorRotFun R
        invFun := mirrorRotInvFun R
        left_inv := mirrorRotFun_left_inv R
        right_inv := mirrorRotFun_right_inv R }
    change ρ.SameCycle d₁ d₂
    rcases d₁ with ⟨⟨⟨w, u⟩ | ⟨w_e, d⟩, y₁⟩, h1⟩
    · rcases d₂ with ⟨⟨x₂, y₂⟩, h2⟩
      have hx2 : x₂ = .inl (w, u) := hfst.symm
      subst hx2
      let τ : Equiv.Perm (bufGraph G R).Dart :=
        if Even w.1.length then (bufRotScheme R).rot else (bufRotScheme R).rev.rot
      have hcomm : ∀ (a : (bufGraph G R).Dart), a.fst = .inl u →
          ρ (sheetDart w a) = sheetDart w (τ a) := by
        intro a ha
        rcases a with ⟨⟨x, y⟩, hay⟩
        have hx : x = .inl u := ha; subst hx
        change mirrorRotFun R ⟨(.inl (w, u), sheetMk G R w y),
          (mirrorGraph_adj_sheetMk G R w (.inl u) y).mpr hay⟩ = _
        dsimp only [mirrorRotFun, τ]
        rw [unliftBufDart_sheetDart w y hay]
        by_cases he : Even w.1.length
        · rw [ite_eq_left he, ite_eq_left he]
        · rw [ite_eq_right he, ite_eq_right he]
      have hτ_fst : ∀ a : (bufGraph G R).Dart, (τ a).fst = a.fst := fun a ↦ by
        dsimp only [τ]; split_ifs
        · exact (bufRotScheme R).fst_rot a
        · exact (bufRotScheme R).rev.fst_rot a
      have hτ_inv_fst : ∀ a : (bufGraph G R).Dart, (τ⁻¹ a).fst = a.fst := fun a ↦ by
        have h := hτ_fst (τ⁻¹ a)
        rw [Equiv.Perm.inv_def, τ.apply_symm_apply] at h; exact h.symm
      have hτ_pow_fst : ∀ (m : ℤ) (a : (bufGraph G R).Dart), ((τ ^ m) a).fst = a.fst := by
        intro m
        induction m using Int.induction_on with
        | zero => intro a; rfl
        | succ n ih =>
          intro a
          rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hτ_fst, ih]
        | pred n ih =>
          intro a
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
            hτ_inv_fst, ih]
      have hpow : ∀ (k : ℤ) (a : (bufGraph G R).Dart), a.fst = .inl u →
          (ρ ^ k) (sheetDart w a) = sheetDart w ((τ ^ k) a) := by
        intro k
        induction k using Int.induction_on with
        | zero => intro a _; rfl
        | succ n ih =>
          intro a ha
          rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih a ha,
            hcomm _ ((hτ_pow_fst n a).trans ha), zpow_add, zpow_one, Equiv.Perm.mul_apply]
        | pred n ih =>
          intro a ha
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih a ha,
            zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
          apply ρ.injective
          rw [Equiv.Perm.inv_def, ρ.apply_symm_apply,
            hcomm _ ((hτ_inv_fst _).trans ((hτ_pow_fst _ a).trans ha)),
            Equiv.Perm.inv_def, τ.apply_symm_apply]
      let a₁ := unliftBufDart y₁ h1
      let a₂ := unliftBufDart y₂ h2
      have ha₁ : a₁.fst = .inl u := unliftBufDart_fst y₁ h1
      have ha₂ : a₂.fst = .inl u := unliftBufDart_fst y₂ h2
      have hsc : τ.SameCycle a₁ a₂ := by
        dsimp only [τ]; split_ifs
        · exact (bufRotScheme R).sameCycle_of_fst_eq (ha₁.trans ha₂.symm)
        · exact (bufRotScheme R).rev.sameCycle_of_fst_eq (ha₁.trans ha₂.symm)
      obtain ⟨k, hk⟩ := hsc
      refine ⟨k, ?_⟩
      rw [← sheetDart_unliftBufDart y₁ h1, ← sheetDart_unliftBufDart y₂ h2,
        hpow k a₁ ha₁, hk]
    · -- At `.inr (w_e, d)`: every incident dart lies in the 6-cycle starting at `d_next`.
      rcases d₂ with ⟨⟨x₂, y₂⟩, h2⟩
      have hx2 : x₂ = .inr (w_e, d) := hfst.symm
      subst hx2
      let w_o := stepLeft ⟦d⟧ w_e.1
      have hne_o : w_o ≠ w_e.1 := stepLeft_ne_self ⟦d⟧ w_e.1
      let e0 : (mirrorGraph G R).Dart :=
        ⟨(.inr (w_e, d), .inr (w_e, infFacePerm R d)), ⟨rfl, Or.inl rfl⟩⟩
      let e1 : (mirrorGraph G R).Dart :=
        ⟨(.inr (w_e, d), .inl (w_e.1, d.1.snd)), ⟨Or.inl rfl, Or.inr rfl⟩⟩
      let e2 : (mirrorGraph G R).Dart :=
        ⟨(.inr (w_e, d), .inl (w_e.1, d.1.fst)), ⟨Or.inl rfl, Or.inl rfl⟩⟩
      let e3 : (mirrorGraph G R).Dart :=
        ⟨(.inr (w_e, d), .inr (w_e, (infFacePerm R)⁻¹ d)),
          ⟨rfl, Or.inr ((infFacePerm R).apply_symm_apply d)⟩⟩
      let e4 : (mirrorGraph G R).Dart :=
        ⟨(.inr (w_e, d), .inl (w_o, d.1.fst)), ⟨Or.inr rfl, Or.inl rfl⟩⟩
      let e5 : (mirrorGraph G R).Dart :=
        ⟨(.inr (w_e, d), .inl (w_o, d.1.snd)), ⟨Or.inr rfl, Or.inr rfl⟩⟩
      have h01 : ρ e0 = e1 := by
        change mirrorRotFun R e0 = e1; dsimp only [mirrorRotFun, e0, e1]; rw [ite_eq_left rfl]
      have h12 : ρ e1 = e2 := by
        change mirrorRotFun R e1 = e2
        dsimp only [mirrorRotFun, e1, e2]; rw [ite_eq_left rfl, ite_eq_left rfl]
      have h23 : ρ e2 = e3 := by
        change mirrorRotFun R e2 = e3
        dsimp only [mirrorRotFun, e2, e3]; rw [ite_eq_left rfl, ite_eq_right d.1.adj.ne.symm]
      have h34 : ρ e3 = e4 := by
        change mirrorRotFun R e3 = e4
        dsimp only [mirrorRotFun, e3, e4]; rw [ite_eq_right (infFacePerm_ne_inv R d)]
      have h45 : ρ e4 = e5 := by
        change mirrorRotFun R e4 = e5
        dsimp only [mirrorRotFun, e4, e5]; rw [ite_eq_right hne_o, ite_eq_left rfl]
      have hsc_e0 : ∀ e : (mirrorGraph G R).Dart,
          e.fst = .inr (w_e, d) → ρ.SameCycle e0 e := by
        intro e he
        rcases e with ⟨⟨x, ⟨w, u⟩ | ⟨w_e', d'⟩⟩, ha⟩
        · have hx : x = .inr (w_e, d) := he; subst hx
          rcases ha with ⟨rfl | rfl, rfl | rfl⟩
          · exact ⟨2, by
              rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply,
                h01, h12]⟩
          · exact ⟨1, by rw [zpow_one, h01]⟩
          · exact ⟨4, by
              rw [show (4 : ℤ) = 1 + (1 + (1 + 1)) from rfl]
              simp only [zpow_add, zpow_one, Equiv.Perm.mul_apply, h01, h12, h23, h34]; rfl⟩
          · exact ⟨5, by
              rw [show (5 : ℤ) = 1 + (1 + (1 + (1 + 1))) from rfl]
              simp only [zpow_add, zpow_one, Equiv.Perm.mul_apply, h01, h12, h23, h34, h45]; rfl⟩
        · have hx : x = .inr (w_e, d) := he; subst hx
          rcases ha with ⟨rfl, rfl | hd'⟩
          · exact ⟨0, rfl⟩
          · have hinv : d' = (infFacePerm R)⁻¹ d := by
              rw [← hd', Equiv.Perm.inv_def, (infFacePerm R).symm_apply_apply]
            subst hinv
            exact ⟨3, by
              rw [show (3 : ℤ) = 1 + (1 + 1) from rfl]
              simp only [zpow_add, zpow_one, Equiv.Perm.mul_apply, h01, h12, h23]; rfl⟩
      exact (hsc_e0 _ rfl).symm.trans (hsc_e0 _ rfl)

lemma mirrorRotScheme_rot_sheetDart_even (R : G.RotationScheme) {w : RedWord (InfFace G R)}
    (hw : Even w.1.length) (a : (bufGraph G R).Dart) (ha : ∃ u : V, a.fst = .inl u) :
    (mirrorRotScheme R).rot (sheetDart w a) = sheetDart w ((bufRotScheme R).rot a) := by
  rcases a with ⟨⟨x, y⟩, h⟩
  obtain ⟨u, rfl⟩ := ha
  change mirrorRotFun R ⟨(.inl (w, u), sheetMk G R w y),
    (mirrorGraph_adj_sheetMk G R w (.inl u) y).mpr h⟩ = _
  dsimp only [mirrorRotFun]
  rw [ite_eq_left hw, unliftBufDart_sheetDart]

lemma mirrorRotScheme_rot_sheetDart_odd (R : G.RotationScheme) {w : RedWord (InfFace G R)}
    (hw : ¬ Even w.1.length) (a : (bufGraph G R).Dart) (ha : ∃ u : V, a.fst = .inl u) :
    (mirrorRotScheme R).rot (sheetDart w a) = sheetDart w ((bufRotScheme R).rev.rot a) := by
  rcases a with ⟨⟨x, y⟩, h⟩
  obtain ⟨u, rfl⟩ := ha
  change mirrorRotFun R ⟨(.inl (w, u), sheetMk G R w y),
    (mirrorGraph_adj_sheetMk G R w (.inl u) y).mpr h⟩ = _
  dsimp only [mirrorRotFun]
  rw [ite_eq_right hw, unliftBufDart_sheetDart]

/-- Explicit 6-cycle of `(mirrorRotScheme R).rot` at every rim vertex `.inr (w_e, d)`. -/
lemma mirrorRotScheme_rot_inr_cycle (R : G.RotationScheme)
    (w_e : EvenWord (InfFace G R)) (d : InfDart R) :
    let MRot := mirrorRotScheme R
    let w_o := stepLeft ⟦d⟧ w_e.1
    let e0 : (mirrorGraph G R).Dart :=
      ⟨(.inr (w_e, d), .inr (w_e, infFacePerm R d)), ⟨rfl, Or.inl rfl⟩⟩
    let e1 : (mirrorGraph G R).Dart :=
      ⟨(.inr (w_e, d), .inl (w_e.1, d.1.snd)), ⟨Or.inl rfl, Or.inr rfl⟩⟩
    let e2 : (mirrorGraph G R).Dart :=
      ⟨(.inr (w_e, d), .inl (w_e.1, d.1.fst)), ⟨Or.inl rfl, Or.inl rfl⟩⟩
    let e3 : (mirrorGraph G R).Dart :=
      ⟨(.inr (w_e, d), .inr (w_e, (infFacePerm R)⁻¹ d)),
        ⟨rfl, Or.inr ((infFacePerm R).apply_symm_apply d)⟩⟩
    let e4 : (mirrorGraph G R).Dart :=
      ⟨(.inr (w_e, d), .inl (w_o, d.1.fst)), ⟨Or.inr rfl, Or.inl rfl⟩⟩
    let e5 : (mirrorGraph G R).Dart :=
      ⟨(.inr (w_e, d), .inl (w_o, d.1.snd)), ⟨Or.inr rfl, Or.inr rfl⟩⟩
    MRot.rot e0 = e1 ∧ MRot.rot e1 = e2 ∧ MRot.rot e2 = e3 ∧
    MRot.rot e3 = e4 ∧ MRot.rot e4 = e5 ∧ MRot.rot e5 = e0 := by
  intro MRot w_o e0 e1 e2 e3 e4 e5
  have hne_o : w_o ≠ w_e.1 := stepLeft_ne_self ⟦d⟧ w_e.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change mirrorRotFun R e0 = e1; dsimp only [mirrorRotFun, e0, e1]; rw [ite_eq_left rfl]
  · change mirrorRotFun R e1 = e2
    dsimp only [mirrorRotFun, e1, e2]; rw [ite_eq_left rfl, ite_eq_left rfl]
  · change mirrorRotFun R e2 = e3
    dsimp only [mirrorRotFun, e2, e3]; rw [ite_eq_left rfl, ite_eq_right d.1.adj.ne.symm]
  · change mirrorRotFun R e3 = e4
    dsimp only [mirrorRotFun, e3, e4]; rw [ite_eq_right (infFacePerm_ne_inv R d)]
  · change mirrorRotFun R e4 = e5
    dsimp only [mirrorRotFun, e4, e5]; rw [ite_eq_right hne_o, ite_eq_left rfl]
  · change mirrorRotFun R e5 = e0
    dsimp only [mirrorRotFun, e5, e0]; rw [ite_eq_right hne_o, ite_eq_right d.1.adj.ne]

/-! ### Every Face of `mirrorRotScheme` is Finite -/

private lemma hasFiniteFace_of_three_cycle {W : Type*} {H : SimpleGraph W}
    (RH : H.RotationScheme) {d₀ d₁ d₂ : H.Dart}
    (h01 : RH.facePerm d₀ = d₁) (h12 : RH.facePerm d₁ = d₂)
    (h20 : RH.facePerm d₂ = d₀) :
    RH.HasFiniteFace d₀ ∧ RH.HasFiniteFace d₁ ∧ RH.HasFiniteFace d₂ := by
  have h0 : RH.HasFiniteFace d₀ :=
    ⟨3, by decide, by
      rw [show (3 : ℕ) = 1 + (1 + 1) from rfl, pow_add, pow_add, pow_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h01, h12, h20]⟩
  have h1 : RH.HasFiniteFace d₁ := h01 ▸ (RH.hasFiniteFace_facePerm_iff d₀).mpr h0
  have h2 : RH.HasFiniteFace d₂ := h12 ▸ (RH.hasFiniteFace_facePerm_iff d₁).mpr h1
  exact ⟨h0, h1, h2⟩

private lemma bufRotScheme_rev_rot_inl_inl_fin (R : G.RotationScheme) (a : G.Dart)
    (h : R.HasFiniteFace a) :
    (bufRotScheme R).rev.rot ⟨(.inl a.fst, .inl a.snd), a.adj⟩ =
      ⟨(.inl a.fst, .inl (R.rot⁻¹ a).snd), by
        have hf : (R.rot⁻¹ a).fst = a.fst := R.rev.fst_rot a
        exact hf ▸ (R.rot⁻¹ a).adj⟩ := by
  change (bufRotScheme R).rot⁻¹ _ = _
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  let b : G.Dart := R.rot⁻¹ a
  have hb_rot : R.rot b = a := by simp only [b, Equiv.Perm.inv_def, R.rot.apply_symm_apply]
  have hb_fin : R.HasFiniteFace b.symm := by
    rw [R.hasFiniteFace_symm_iff_rot, hb_rot]; exact h
  have hstep := bufRotScheme_rot_inl_inl_fin R b hb_fin
  have hbf : b.fst = a.fst := R.rev.fst_rot a
  have hsrc : (⟨(.inl a.fst, .inl b.snd), hbf ▸ b.adj⟩ : (bufGraph G R).Dart) =
      ⟨(.inl b.fst, .inl b.snd), b.adj⟩ :=
    Dart.ext _ _ (Prod.ext (congrArg Sum.inl hbf.symm) rfl)
  rw [hsrc, hstep]
  exact Dart.ext _ _ (Prod.ext
    (congrArg Sum.inl (congrArg (fun z : G.Dart ↦ z.fst) hb_rot.symm))
    (congrArg Sum.inl (congrArg (fun z : G.Dart ↦ z.snd) hb_rot.symm)))

private lemma bufRotScheme_rev_rot_inl_inl_inf (R : G.RotationScheme) (d : InfDart R) :
    (bufRotScheme R).rev.rot ⟨(.inl d.1.fst, .inl d.1.snd), d.1.adj⟩ =
      ⟨(.inl d.1.fst, .inr d), Or.inl rfl⟩ := by
  change (bufRotScheme R).rot⁻¹ _ = _
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  exact (bufRotScheme_rot_inl_inr_fst R d).symm

private lemma bufRotScheme_rev_rot_inl_inr_snd (R : G.RotationScheme) (d : InfDart R) :
    (bufRotScheme R).rev.rot ⟨(.inl d.1.snd, .inr d), Or.inr rfl⟩ =
      ⟨(.inl d.1.snd, .inl d.1.fst), d.1.adj.symm⟩ := by
  change (bufRotScheme R).rot⁻¹ _ = _
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  have hstep := bufRotScheme_rot_inl_inl_inf R d.1.symm (by simpa using d.2)
  exact hstep.symm.trans (Dart.ext _ _ rfl)

private lemma bufRotScheme_rev_rot_inl_inr_fst (R : G.RotationScheme) (d : InfDart R) :
    (bufRotScheme R).rev.rot ⟨(.inl d.1.fst, .inr d), Or.inl rfl⟩ =
      ⟨(.inl d.1.fst, .inr ((infFacePerm R)⁻¹ d)), Or.inr (infFacePerm_inv_snd R d)⟩ := by
  change (bufRotScheme R).rot⁻¹ _ = _
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  let dp : InfDart R := (infFacePerm R)⁻¹ d
  have hstep := bufRotScheme_rot_inl_inr_snd R dp
  have hsnd : dp.1.snd = d.1.fst := infFacePerm_inv_snd R d
  have hnext : infFacePerm R dp = d := (infFacePerm R).apply_symm_apply d
  have hsrc : (⟨(.inl d.1.fst, .inr dp), Or.inr hsnd⟩ : (bufGraph G R).Dart) =
      ⟨(.inl dp.1.snd, .inr dp), Or.inr rfl⟩ :=
    Dart.ext _ _ (Prod.ext (congrArg Sum.inl hsnd.symm) rfl)
  rw [hsrc, hstep]
  exact Dart.ext _ _ (Prod.ext (congrArg Sum.inl hsnd.symm) (congrArg Sum.inr hnext.symm))

/-- Every edge and corner triangle along an infinite face `(w_e, d)` is a 3-cycle of
`(mirrorRotScheme R).facePerm`. -/
private lemma mirrorRotScheme_hasFiniteFace_even_edge (R : G.RotationScheme)
    (w_e : EvenWord (InfFace G R)) (d : InfDart R) :
    let MRot := mirrorRotScheme R
    let d0 : (mirrorGraph G R).Dart :=
      ⟨(.inl (w_e.1, d.1.fst), .inl (w_e.1, d.1.snd)), ⟨rfl, d.1.adj⟩⟩
    let d1 : (mirrorGraph G R).Dart :=
      ⟨(.inl (w_e.1, d.1.snd), .inr (w_e, d)), ⟨Or.inl rfl, Or.inr rfl⟩⟩
    let d2 : (mirrorGraph G R).Dart :=
      ⟨(.inr (w_e, d), .inl (w_e.1, d.1.fst)), ⟨Or.inl rfl, Or.inl rfl⟩⟩
    MRot.HasFiniteFace d0 ∧ MRot.HasFiniteFace d1 ∧ MRot.HasFiniteFace d2 := by
  intro MRot d0 d1 d2
  have hcyc := mirrorRotScheme_rot_inr_cycle R w_e d
  have hev : evenWord w_e.1 ⟦d⟧ = w_e := Subtype.ext (evenWord_of_even w_e.2 ⟦d⟧)
  refine hasFiniteFace_of_three_cycle MRot ?_ ?_ ?_
  · rw [RotationScheme.facePerm_apply]
    dsimp only [MRot]
    have hs : d0.symm = sheetDart w_e.1 ⟨(.inl d.1.snd, .inl d.1.fst), d.1.adj.symm⟩ := rfl
    rw [hs, mirrorRotScheme_rot_sheetDart_even R w_e.2 _ ⟨_, rfl⟩]
    have hrot := bufRotScheme_rot_inl_inl_inf R d.1.symm (by simpa using d.2)
    change sheetDart w_e.1
      ((bufRotScheme R).rot ⟨(.inl d.1.symm.fst, .inl d.1.symm.snd), _⟩) = d1
    rw [hrot]
    exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (Prod.ext hev rfl)))
  · rw [RotationScheme.facePerm_apply]; exact hcyc.2.1
  · rw [RotationScheme.facePerm_apply]
    dsimp only [MRot]
    have hs : d2.symm = sheetDart w_e.1 ⟨(.inl d.1.fst, .inr d), Or.inl rfl⟩ :=
      Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (Prod.ext hev.symm rfl)))
    rw [hs, mirrorRotScheme_rot_sheetDart_even R w_e.2 _ ⟨_, rfl⟩,
      bufRotScheme_rot_inl_inr_fst]
    rfl

private lemma mirrorRotScheme_hasFiniteFace_odd_edge (R : G.RotationScheme)
    (w_e : EvenWord (InfFace G R)) (d : InfDart R) :
    let MRot := mirrorRotScheme R
    let w_o := stepLeft ⟦d⟧ w_e.1
    let d0 : (mirrorGraph G R).Dart :=
      ⟨(.inl (w_o, d.1.snd), .inl (w_o, d.1.fst)), ⟨rfl, d.1.adj.symm⟩⟩
    let d1 : (mirrorGraph G R).Dart :=
      ⟨(.inl (w_o, d.1.fst), .inr (w_e, d)), ⟨Or.inr rfl, Or.inl rfl⟩⟩
    let d2 : (mirrorGraph G R).Dart :=
      ⟨(.inr (w_e, d), .inl (w_o, d.1.snd)), ⟨Or.inr rfl, Or.inr rfl⟩⟩
    MRot.HasFiniteFace d0 ∧ MRot.HasFiniteFace d1 ∧ MRot.HasFiniteFace d2 := by
  intro MRot w_o d0 d1 d2
  have hodd : ¬ Even w_o.1.length := (even_stepLeft_iff ⟦d⟧ w_e.1).not.mpr (not_not.mpr w_e.2)
  have hcyc := mirrorRotScheme_rot_inr_cycle R w_e d
  have hev_o : evenWord w_o ⟦d⟧ = w_e :=
    evenWord_eq_of_eq_or_stepLeft (Or.inr rfl)
  refine hasFiniteFace_of_three_cycle MRot ?_ ?_ ?_
  · rw [RotationScheme.facePerm_apply]
    dsimp only [MRot]
    have hs : d0.symm = sheetDart w_o ⟨(.inl d.1.fst, .inl d.1.snd), d.1.adj⟩ := rfl
    rw [hs, mirrorRotScheme_rot_sheetDart_odd R hodd _ ⟨_, rfl⟩,
      bufRotScheme_rev_rot_inl_inl_inf]
    exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (Prod.ext hev_o rfl)))
  · rw [RotationScheme.facePerm_apply]; exact hcyc.2.2.2.2.1
  · rw [RotationScheme.facePerm_apply]
    dsimp only [MRot]
    have hs : d2.symm = sheetDart w_o ⟨(.inl d.1.snd, .inr d), Or.inr rfl⟩ :=
      Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (Prod.ext hev_o.symm rfl)))
    rw [hs, mirrorRotScheme_rot_sheetDart_odd R hodd _ ⟨_, rfl⟩,
      bufRotScheme_rev_rot_inl_inr_snd]
    rfl

private lemma mirrorRotScheme_hasFiniteFace_even_corner (R : G.RotationScheme)
    (w_e : EvenWord (InfFace G R)) (d : InfDart R) :
    let MRot := mirrorRotScheme R
    let dn := infFacePerm R d
    let d0 : (mirrorGraph G R).Dart :=
      ⟨(.inr (w_e, dn), .inr (w_e, d)), ⟨rfl, Or.inr rfl⟩⟩
    let d1 : (mirrorGraph G R).Dart :=
      ⟨(.inr (w_e, d), .inl (w_e.1, d.1.snd)), ⟨Or.inl rfl, Or.inr rfl⟩⟩
    let d2 : (mirrorGraph G R).Dart :=
      ⟨(.inl (w_e.1, d.1.snd), .inr (w_e, dn)),
        ⟨Or.inl rfl, Or.inl (R.fst_facePerm d.1)⟩⟩
    MRot.HasFiniteFace d0 ∧ MRot.HasFiniteFace d1 ∧ MRot.HasFiniteFace d2 := by
  intro MRot dn d0 d1 d2
  have hcyc_d := mirrorRotScheme_rot_inr_cycle R w_e d
  have hcyc_dn := mirrorRotScheme_rot_inr_cycle R w_e dn
  have hfst : dn.1.fst = d.1.snd := R.fst_facePerm d.1
  have hprev : (infFacePerm R)⁻¹ dn = d := (infFacePerm R).symm_apply_apply d
  have hev_d : evenWord w_e.1 ⟦d⟧ = w_e := Subtype.ext (evenWord_of_even w_e.2 ⟦d⟧)
  have hev_dn : evenWord w_e.1 ⟦dn⟧ = w_e := Subtype.ext (evenWord_of_even w_e.2 ⟦dn⟧)
  refine hasFiniteFace_of_three_cycle MRot ?_ ?_ ?_
  · rw [RotationScheme.facePerm_apply]; exact hcyc_d.1
  · rw [RotationScheme.facePerm_apply]
    dsimp only [MRot]
    have hs : d1.symm = sheetDart w_e.1 ⟨(.inl d.1.snd, .inr d), Or.inr rfl⟩ :=
      Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (Prod.ext hev_d.symm rfl)))
    rw [hs, mirrorRotScheme_rot_sheetDart_even R w_e.2 _ ⟨_, rfl⟩,
      bufRotScheme_rot_inl_inr_snd]
    exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (Prod.ext hev_dn rfl)))
  · rw [RotationScheme.facePerm_apply]
    have hs : d2.symm =
        ⟨(.inr (w_e, dn), .inl (w_e.1, dn.1.fst)), ⟨Or.inl rfl, Or.inl rfl⟩⟩ :=
      Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (Prod.ext rfl hfst.symm)))
    rw [hs, hcyc_dn.2.2.1]
    exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (Prod.ext rfl hprev)))

private lemma mirrorRotScheme_hasFiniteFace_odd_corner (R : G.RotationScheme)
    (w_e : EvenWord (InfFace G R)) (d : InfDart R) :
    let MRot := mirrorRotScheme R
    let dn := infFacePerm R d
    let w_o := stepLeft ⟦d⟧ w_e.1
    let d0 : (mirrorGraph G R).Dart :=
      ⟨(.inr (w_e, d), .inr (w_e, dn)), ⟨rfl, Or.inl rfl⟩⟩
    let d1 : (mirrorGraph G R).Dart :=
      ⟨(.inr (w_e, dn), .inl (w_o, d.1.snd)),
        ⟨Or.inr (by rw [infFace_mk_infFacePerm]), Or.inl (R.fst_facePerm d.1)⟩⟩
    let d2 : (mirrorGraph G R).Dart :=
      ⟨(.inl (w_o, d.1.snd), .inr (w_e, d)), ⟨Or.inr rfl, Or.inr rfl⟩⟩
    MRot.HasFiniteFace d0 ∧ MRot.HasFiniteFace d1 ∧ MRot.HasFiniteFace d2 := by
  intro MRot dn w_o d0 d1 d2
  have hodd : ¬ Even w_o.1.length := (even_stepLeft_iff ⟦d⟧ w_e.1).not.mpr (not_not.mpr w_e.2)
  have hcyc_d := mirrorRotScheme_rot_inr_cycle R w_e d
  have hcyc_dn := mirrorRotScheme_rot_inr_cycle R w_e dn
  have hfst : dn.1.fst = d.1.snd := R.fst_facePerm d.1
  have hprev : (infFacePerm R)⁻¹ dn = d := (infFacePerm R).symm_apply_apply d
  have hface_dn : (⟦dn⟧ : InfFace G R) = ⟦d⟧ := infFace_mk_infFacePerm d
  have hev_o : evenWord w_o ⟦d⟧ = w_e := evenWord_eq_of_eq_or_stepLeft (Or.inr rfl)
  have hev_o' : evenWord w_o ⟦dn⟧ = w_e := by rw [hface_dn]; exact hev_o
  refine hasFiniteFace_of_three_cycle MRot ?_ ?_ ?_
  · rw [RotationScheme.facePerm_apply]
    have hs : d0.symm = ⟨(.inr (w_e, dn), .inr (w_e, (infFacePerm R)⁻¹ dn)),
        ⟨rfl, Or.inr ((infFacePerm R).apply_symm_apply dn)⟩⟩ :=
      Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inr (Prod.ext rfl hprev.symm)))
    rw [hs, hcyc_dn.2.2.2.1]
    exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (Prod.ext (by rw [hface_dn]) hfst)))
  · rw [RotationScheme.facePerm_apply]
    dsimp only [MRot]
    have hs : d1.symm = sheetDart w_o ⟨(.inl dn.1.fst, .inr dn), Or.inl rfl⟩ :=
      Dart.ext _ _ (Prod.ext
        (congrArg Sum.inl (Prod.ext rfl hfst.symm))
        (congrArg Sum.inr (Prod.ext hev_o'.symm rfl)))
    rw [hs, mirrorRotScheme_rot_sheetDart_odd R hodd _ ⟨_, rfl⟩,
      bufRotScheme_rev_rot_inl_inr_fst]
    exact Dart.ext _ _ (Prod.ext
      (congrArg Sum.inl (Prod.ext rfl hfst))
      (congrArg Sum.inr (Prod.ext (by rw [hprev]; exact hev_o) hprev)))
  · rw [RotationScheme.facePerm_apply]; exact hcyc_d.2.2.2.2.2

/-- **All faces of `(mirrorGraph G R, mirrorRotScheme R)` are finite.** -/
theorem mirrorRotScheme_hasFiniteFace_all (R : G.RotationScheme) (e : (mirrorGraph G R).Dart) :
    (mirrorRotScheme R).HasFiniteFace e := by
  let MRot := mirrorRotScheme R
  rcases e with ⟨⟨⟨w, u⟩ | ⟨w_e, d⟩, ⟨w', v⟩ | ⟨w_e', d'⟩⟩, hadj⟩
  · -- Interior dart `(.inl (w, u) → .inl (w, v))`.
    obtain ⟨rfl, huv⟩ := hadj
    let a : G.Dart := ⟨(u, v), huv⟩
    by_cases he : Even w.1.length
    · by_cases hfin : R.HasFiniteFace a
      · -- Lifts the finite face of `R` on even sheet `w`.
        have ⟨n, hn, hpow⟩ := hfin
        refine ⟨n, hn, ?_⟩
        have hstep : ∀ (k : ℕ),
            (MRot.facePerm ^ k) ⟨(.inl (w, a.fst), .inl (w, a.snd)), ⟨rfl, a.adj⟩⟩ =
              ⟨(.inl (w, ((R.facePerm ^ k) a).fst), .inl (w, ((R.facePerm ^ k) a).snd)),
                ⟨rfl, ((R.facePerm ^ k) a).adj⟩⟩ := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, RotationScheme.facePerm_apply]
            dsimp only [MRot]
            let ak := (R.facePerm ^ k) a
            have hfin_k : R.HasFiniteFace ak := by
              have : R.facePerm.SameCycle a ak := ⟨(k : ℤ), by simp [ak]⟩
              exact (R.hasFiniteFace_sameCycle this).mp hfin
            have hs : (⟨(.inl (w, ak.fst), .inl (w, ak.snd)), ⟨rfl, ak.adj⟩⟩ :
                (mirrorGraph G R).Dart).symm =
                sheetDart w ⟨(.inl ak.symm.fst, .inl ak.symm.snd), ak.symm.adj⟩ := rfl
            rw [hs, mirrorRotScheme_rot_sheetDart_even R he _ ⟨_, rfl⟩,
              bufRotScheme_rot_inl_inl_fin R ak.symm (by simpa using hfin_k)]
            have heq : R.rot ak.symm = (R.facePerm ^ (k + 1)) a := by
              rw [pow_succ', Equiv.Perm.mul_apply, RotationScheme.facePerm_apply]
            apply Dart.ext; apply Prod.ext
            · exact congrArg Sum.inl (Prod.ext rfl (R.fst_rot ak.symm |>.trans
                (R.fst_facePerm ak).symm |>.trans
                (congrArg (fun z : G.Dart ↦ z.fst) (by
                  rw [pow_succ', Equiv.Perm.mul_apply]))))
            · exact congrArg Sum.inl (Prod.ext rfl (congrArg (fun z : G.Dart ↦ z.snd) heq))
        rw [hstep n]
        exact Dart.ext _ _ (Prod.ext
          (congrArg Sum.inl (Prod.ext rfl (congrArg (fun z : G.Dart ↦ z.fst) hpow)))
          (congrArg Sum.inl (Prod.ext rfl (congrArg (fun z : G.Dart ↦ z.snd) hpow))))
      · exact (mirrorRotScheme_hasFiniteFace_even_edge R ⟨w, he⟩ ⟨a, hfin⟩).1
    · -- Odd sheet `w`.
      by_cases hfin : R.HasFiniteFace a.symm
      · -- Lifts the reversed finite face of `R` on odd sheet `w`.
        have ⟨n, hn, hpow⟩ := hfin
        have hpow_inv : (R.facePerm⁻¹ ^ n) a.symm = a.symm := by
          have hmul : (R.facePerm⁻¹ ^ n) * (R.facePerm ^ n) = 1 := by
            rw [inv_pow, inv_mul_cancel]
          have := congrArg (R.facePerm⁻¹ ^ n) hpow
          rw [← Equiv.Perm.mul_apply, hmul, Equiv.Perm.one_apply] at this
          exact this.symm
        refine ⟨n, hn, ?_⟩
        have hstep : ∀ (k : ℕ),
            (MRot.facePerm ^ k) ⟨(.inl (w, a.fst), .inl (w, a.snd)), ⟨rfl, a.adj⟩⟩ =
              ⟨(.inl (w, ((R.facePerm⁻¹ ^ k) a.symm).symm.fst),
                .inl (w, ((R.facePerm⁻¹ ^ k) a.symm).symm.snd)),
                ⟨rfl, ((R.facePerm⁻¹ ^ k) a.symm).symm.adj⟩⟩ := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, RotationScheme.facePerm_apply]
            dsimp only [MRot]
            let bk := (R.facePerm⁻¹ ^ k) a.symm
            have hfin_k : R.HasFiniteFace bk := by
              have : R.facePerm.SameCycle a.symm bk :=
                ⟨-(k : ℤ), by simp [bk, zpow_neg, zpow_natCast, inv_pow]⟩
              exact (R.hasFiniteFace_sameCycle this).mp hfin
            have hs : (⟨(.inl (w, bk.symm.fst), .inl (w, bk.symm.snd)),
                ⟨rfl, bk.symm.adj⟩⟩ : (mirrorGraph G R).Dart).symm =
                sheetDart w ⟨(.inl bk.fst, .inl bk.snd), bk.adj⟩ := rfl
            rw [hs, mirrorRotScheme_rot_sheetDart_odd R he _ ⟨_, rfl⟩,
              bufRotScheme_rev_rot_inl_inl_fin R bk hfin_k]
            have hnext_eq : R.rot⁻¹ bk = (R.facePerm⁻¹ bk).symm := by
              have h1 : (R.rot⁻¹ bk).symm = R.facePerm⁻¹ bk := by
                rw [Equiv.Perm.inv_def (f := R.facePerm), Equiv.eq_symm_apply,
                  RotationScheme.facePerm_apply, Dart.symm_symm, Equiv.Perm.inv_def,
                  R.rot.apply_symm_apply]
              rw [← Dart.symm_symm (R.rot⁻¹ bk), h1]
            have hnext : R.rot⁻¹ bk = ((R.facePerm⁻¹ ^ (k + 1)) a.symm).symm := by
              rw [pow_succ', Equiv.Perm.mul_apply]; exact hnext_eq
            apply Dart.ext; apply Prod.ext
            · exact congrArg Sum.inl (Prod.ext rfl ((R.rev.fst_rot bk).symm.trans
                (congrArg (fun z : G.Dart ↦ z.fst) hnext)))
            · exact congrArg Sum.inl (Prod.ext rfl (congrArg (fun z : G.Dart ↦ z.snd) hnext))
        rw [hstep n]
        exact Dart.ext _ _ (Prod.ext
          (congrArg Sum.inl (Prod.ext rfl (congrArg (fun z : G.Dart ↦ z.symm.fst) hpow_inv)))
          (congrArg Sum.inl (Prod.ext rfl (congrArg (fun z : G.Dart ↦ z.symm.snd) hpow_inv))))
      · let d_inf : InfDart R := ⟨a.symm, hfin⟩
        let w_e : EvenWord (InfFace G R) := evenWord w ⟦d_inf⟧
        have hw_eq : w = stepLeft ⟦d_inf⟧ w_e.1 := by
          rw [evenWord_of_not_even he, stepLeft_involutive]
        have htri := (mirrorRotScheme_hasFiniteFace_odd_edge R w_e d_inf).1
        have heq : (⟨(.inl (w, u), .inl (w, v)), ⟨rfl, huv⟩⟩ : (mirrorGraph G R).Dart) =
            ⟨(.inl (stepLeft ⟦d_inf⟧ w_e.1, d_inf.1.snd),
              .inl (stepLeft ⟦d_inf⟧ w_e.1, d_inf.1.fst)), ⟨rfl, d_inf.1.adj.symm⟩⟩ :=
          Dart.ext _ _ (Prod.ext (congrArg Sum.inl (Prod.ext hw_eq rfl))
            (congrArg Sum.inl (Prod.ext hw_eq rfl)))
        rw [heq]; exact htri
  · -- Mixed dart `(.inl (w, u) → .inr (w_e', d'))`.
    rcases hadj with ⟨rfl | rfl, rfl | rfl⟩
    · let dp := (infFacePerm R)⁻¹ d'
      have htri := (mirrorRotScheme_hasFiniteFace_even_corner R w_e' dp).2.2
      have heq : (⟨(.inl (w_e'.1, d'.1.fst), .inr (w_e', d')), ⟨Or.inl rfl, Or.inl rfl⟩⟩ :
          (mirrorGraph G R).Dart) =
          ⟨(.inl (w_e'.1, dp.1.snd), .inr (w_e', infFacePerm R dp)),
            ⟨Or.inl rfl, Or.inl (R.fst_facePerm dp.1)⟩⟩ :=
        Dart.ext _ _ (Prod.ext (congrArg Sum.inl (Prod.ext rfl (infFacePerm_inv_snd R d').symm))
          (congrArg Sum.inr (Prod.ext rfl ((infFacePerm R).apply_symm_apply d').symm)))
      rw [heq]; exact htri
    · exact (mirrorRotScheme_hasFiniteFace_even_edge R w_e' d').2.1
    · exact (mirrorRotScheme_hasFiniteFace_odd_edge R w_e' d').2.1
    · exact (mirrorRotScheme_hasFiniteFace_odd_corner R w_e' d').2.2
  · -- Mixed dart `(.inr (w_e, d) → .inl (w', v))`.
    rcases hadj with ⟨rfl | rfl, rfl | rfl⟩
    · exact (mirrorRotScheme_hasFiniteFace_even_edge R w_e d).2.2
    · exact (mirrorRotScheme_hasFiniteFace_even_corner R w_e d).2.1
    · let dp := (infFacePerm R)⁻¹ d
      have htri := (mirrorRotScheme_hasFiniteFace_odd_corner R w_e dp).2.1
      have hface_dp : (⟦dp⟧ : InfFace G R) = ⟦d⟧ := infFace_mk_infFacePerm_inv d
      have heq : (⟨(.inr (w_e, d), .inl (stepLeft ⟦d⟧ w_e.1, d.1.fst)),
          ⟨Or.inr rfl, Or.inl rfl⟩⟩ : (mirrorGraph G R).Dart) =
          ⟨(.inr (w_e, infFacePerm R dp), .inl (stepLeft ⟦dp⟧ w_e.1, dp.1.snd)),
            ⟨Or.inr (by rw [infFace_mk_infFacePerm]), Or.inl (R.fst_facePerm dp.1)⟩⟩ :=
        Dart.ext _ _ (Prod.ext
          (congrArg Sum.inr (Prod.ext rfl ((infFacePerm R).apply_symm_apply d).symm))
          (congrArg Sum.inl (Prod.ext (by rw [hface_dp]) (infFacePerm_inv_snd R d).symm)))
      rw [heq]; exact htri
    · exact (mirrorRotScheme_hasFiniteFace_odd_edge R w_e d).2.2
  · -- Rim dart `(.inr (w_e, d) → .inr (w_e', d'))`.
    rcases hadj with ⟨rfl, rfl | rfl⟩
    · exact (mirrorRotScheme_hasFiniteFace_odd_corner R w_e d).1
    · exact (mirrorRotScheme_hasFiniteFace_even_corner R w_e d').1

end MirrorRotation

end SimpleGraph
