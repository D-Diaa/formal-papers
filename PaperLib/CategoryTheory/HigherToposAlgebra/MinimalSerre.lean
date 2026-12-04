module

public import PaperLib.CategoryTheory.HigherToposAlgebra.MinimalTrivialization
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# Serre Fibrations from Minimal Kan Fibrations and Right Properness

This module proves that the geometric realization of every minimal Kan fibration is a Serre
fibration (`SSet.serreFibrations_toTop_of_isMinimalFibration`) and deduces right properness of the
Kan–Quillen model structure on simplicial sets (`SSet.weakEquivalence_of_isPullback_of_fibration`).

## Main declarations

* `SSet.serreFibrations_toTop_of_isMinimalFibration`: for any minimal Kan fibration `p : E ⟶ B`,
  `toTop.map p` belongs to `TauCeti.TopCat.serreFibrations`.
* `SSet.weakEquivalence_of_isPullback_of_fibration`: in any pullback square along a Kan fibration
  `p : E ⟶ B`, the pullback of a weak equivalence `f : Y ⟶ B` is a weak equivalence.
* `SSet.weakEquivalence_pullback_fst_of_fibration`: specialization to `Limits.pullback.fst p f`.
-/

public section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory

open scoped SSet.modelCategoryQuillen Topology

universe u

namespace SSet

section SerreAndRightProperness

/-- Over a connected component of `B`, all vertex fibers of a minimal Kan fibration `p : E ⟶ B`
are isomorphic. -/
private lemma fiber_iso_of_π₀_eq {E B : SSet.{u}} (p : E ⟶ B) [IsMinimalFibration p]
    {v w : B _⦋0⦌} (h : π₀.mk v = π₀.mk w) :
    Nonempty ((fiber p v : SSet.{u}) ≅ fiber p w) := by
  -- Any edge `e : B _⦋1⦌` yields an iso between the fibers at `B.δ 1 e` and `B.δ 0 e`.
  have hedge : ∀ e : B _⦋1⦌,
      Nonempty ((fiber p (B.δ 1 e) : SSet.{u}) ≅ fiber p (B.δ 0 e)) := by
    intro e
    let q : pullback p (yonedaEquiv.symm e) ⟶ Δ[1] := pullback.snd p (yonedaEquiv.symm e)
    have hpb : IsPullback (pullback.fst p (yonedaEquiv.symm e)) q p (yonedaEquiv.symm e) :=
      IsPullback.of_hasPullback p (yonedaEquiv.symm e)
    have : IsMinimalFibration q := IsMinimalFibration.of_isPullback hpb
    obtain ⟨iso, hiso⟩ := exists_iso_fiber_tensor_stdSimplex q
    let F := fiber q (stdSimplex.obj₀Equiv.symm 0)
    -- Fiber of `snd F Δ[1]` over any vertex `i : Fin 2` is isomorphic to `F`.
    have hfib_triv : ∀ i : Fin 2,
        Nonempty ((fiber (snd (F : SSet.{u}) (Δ[1] : SSet.{u}))
          (stdSimplex.obj₀Equiv.symm i) : SSet.{u}) ≅ F) := fun i ↦ by
      let vi : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
      have hpb1 := fiber.isPullback (snd (F : SSet.{u}) (Δ[1] : SSet.{u})) vi
      have hpb2 : IsPullback (lift (𝟙 (F : SSet.{u})) (const vi))
          (stdSimplex.isTerminalObj₀.from (F : SSet.{u}))
          (snd (F : SSet.{u}) (Δ[1] : SSet.{u})) (const vi) :=
        { w := by simp [comp_const]
          isLimit' := ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ fst _ _)
            (fun s ↦ by
              ext : 1
              · simp
              · simp [comp_const, s.condition])
            (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
            (fun s u hu _ ↦ by
              have := congrArg (· ≫ fst (F : SSet.{u}) Δ[1]) hu
              simpa using this)⟩ }
      exact ⟨IsPullback.isoIsPullback _ _ hpb1 hpb2⟩
    have hfib_q : ∀ i : Fin 2,
        Nonempty ((fiber q (stdSimplex.obj₀Equiv.symm i) : SSet.{u}) ≅ F) := fun i ↦ by
      let vi : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
      have hpb_q := fiber.isPullback q vi
      have hpb_t : IsPullback ((fiber (snd (F : SSet.{u}) (Δ[1] : SSet.{u})) vi).ι ≫ iso.hom)
          (stdSimplex.isTerminalObj₀.from _) q (const vi) := by
        have h1 := fiber.isPullback (snd (F : SSet.{u}) (Δ[1] : SSet.{u})) vi
        have h2 : IsPullback iso.hom (snd (F : SSet.{u}) (Δ[1] : SSet.{u})) q (𝟙 Δ[1]) :=
          IsPullback.of_horiz_isIso ⟨by simp [hiso, F]⟩
        simpa [Category.comp_id] using h1.paste_horiz h2
      obtain ⟨e'⟩ := hfib_triv i
      exact ⟨(IsPullback.isoIsPullback _ _ hpb_q hpb_t).trans e'⟩
    have hfib_p : ∀ (i : Fin 2) (v : B _⦋0⦌),
        (yonedaEquiv.symm e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = v →
        Nonempty ((fiber q (stdSimplex.obj₀Equiv.symm i) : SSet.{u}) ≅ fiber p v) := by
      intro i v hv
      have hpb1 := fiber.isPullback q (stdSimplex.obj₀Equiv.symm i)
      have hpb2 := fiber.isPullback p v
      have hconst : const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm i) ≫
          yonedaEquiv.symm e = const v := by
        rw [const_comp, hv]
      have hcomp : IsPullback ((fiber q (stdSimplex.obj₀Equiv.symm i)).ι ≫
          pullback.fst p (yonedaEquiv.symm e)) (stdSimplex.isTerminalObj₀.from _) p (const v) := by
        rw [← hconst]; exact hpb1.paste_horiz hpb
      exact ⟨IsPullback.isoIsPullback _ _ hcomp hpb2⟩
    have hv1 : (yonedaEquiv.symm e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = B.δ 1 e := by
      have h := stdSimplex.δ_comp_yonedaEquiv_symm e (1 : Fin 2)
      have h0 : stdSimplex.δ (1 : Fin 2) = const (X := (Δ[0] : SSet.{u}))
          (stdSimplex.obj₀Equiv.symm 0) :=
        yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
      rw [h0, const_comp] at h
      have h' := congrArg (fun f ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h
      simpa [const_app, yonedaEquiv_symm_app] using h'
    have hv0 : (yonedaEquiv.symm e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = B.δ 0 e := by
      have h := stdSimplex.δ_comp_yonedaEquiv_symm e (0 : Fin 2)
      have h1 : stdSimplex.δ (0 : Fin 2) = const (X := (Δ[0] : SSet.{u}))
          (stdSimplex.obj₀Equiv.symm 1) :=
        yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl)
      rw [h1, const_comp] at h
      have h' := congrArg (fun f ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h
      simpa [const_app, yonedaEquiv_symm_app] using h'
    obtain ⟨e0⟩ := hfib_q 0
    obtain ⟨e1⟩ := hfib_q 1
    obtain ⟨ep0⟩ := hfib_p 0 (B.δ 1 e) hv1
    obtain ⟨ep1⟩ := hfib_p 1 (B.δ 0 e) hv0
    exact ⟨ep0.symm.trans (e0.trans (e1.symm.trans ep1))⟩
  -- Induct on the `EqvGen` relation defining `π₀`.
  have hrel : Relation.EqvGen (π₀Rel (X := B)) v w := (π₀.mk_eq_mk_iff v w).1 h
  clear h
  induction hrel with
  | rel x y hxy =>
    rcases hxy with ⟨e⟩
    obtain ⟨e1, h1, h2⟩ : ∃ e1 : B _⦋1⦌, B.δ 1 e1 = x ∧ B.δ 0 e1 = y :=
      ⟨e.edge, e.src_eq, e.tgt_eq⟩
    clear e
    subst h1; subst h2
    exact hedge e1
  | refl x => exact ⟨Iso.refl _⟩
  | symm x y _ ih => exact let ⟨e⟩ := ih; ⟨e.symm⟩
  | trans x y z _ _ ih1 ih2 => exact let ⟨e1⟩ := ih1; let ⟨e2⟩ := ih2; ⟨e1.trans e2⟩

/-- **Milnor–Quillen–Goerss–Jardine Serre Fibration Theorem**: the geometric realization of every
minimal Kan fibration `p : E ⟶ B` is a Serre fibration. -/
theorem serreFibrations_toTop_of_isMinimalFibration {E B : SSet.{u}} (p : E ⟶ B)
    [IsMinimalFibration p] :
    TauCeti.TopCat.serreFibrations (toTop.map p) := by
  rw [TauCeti.TopCat.mem_serreFibrations_iff_cube]
  intro n f H hH
  -- Step 1: capture the compact image `Set.range H ⊆ |B|` inside a finite subcomplex `B₀ ≤ B`.
  obtain ⟨B₀, hB₀_fin, hH_sub⟩ := sf_ex_fin_subcx_of_isCompact B
    (isCompact_range H.continuous)
  have hB₀_emb : Topology.IsClosedEmbedding (toTop.map B₀.ι) :=
    isClosedEmbedding_toTop_map_of_mono B₀.ι
  -- Factor `H` continuously through `|B₀|`.
  let H₀_fun : unitInterval × (Fin n → unitInterval) → |B₀| := fun t ↦ (hH_sub ⟨t, rfl⟩).choose
  have hH₀_spec : ∀ t, toTop.map B₀.ι (H₀_fun t) = H t := fun t ↦ (hH_sub ⟨t, rfl⟩).choose_spec
  have hH₀_cont : Continuous H₀_fun := by
    rw [hB₀_emb.isInducing.continuous_iff]
    exact H.continuous.congr fun t ↦ (hH₀_spec t).symm
  let H₀ : C(unitInterval × (Fin n → unitInterval), |B₀|) := ⟨H₀_fun, hH₀_cont⟩
  -- Step 2: restrict to the single connected component `B₁ ≤ B₀` containing `H₀ (0, 0)`.
  let c₀ : π₀ B₀.toSSet := B₀.toSSet.π₀EquivZerothHomotopy.symm (.mk (H₀ (0, fun _ ↦ 0)))
  let B₁ : B₀.toSSet.Subcomplex :=
    { obj m := Set.ofPred fun x : B₀.toSSet.obj m ↦
        π₀.mk (B₀.toSSet.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x) = c₀
      map {m₁ m₂} g x hx := by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
        -- Any vertex of `B₀.toSSet.map g x` lies in the same `π₀`-component as vertex `0` of `x`.
        have hcomp : B₀.toSSet.map (SimplexCategory.const ⦋0⦌ m₂.unop 0).op (B₀.toSSet.map g x) =
            B₀.toSSet.map (SimplexCategory.const ⦋0⦌ m₁.unop (g.unop.toOrderHom 0)).op x := by
          rw [← comp_apply, ← B₀.toSSet.map_comp, ← Quiver.Hom.op_unop g, ← op_comp]
          have hhom : SimplexCategory.const ⦋0⦌ m₂.unop 0 ≫ g.unop =
              SimplexCategory.const ⦋0⦌ m₁.unop (g.unop.toOrderHom 0) := by
            ext i; rfl
          rw [hhom]; rfl
        rw [hcomp, ← hx]
        let α : ⦋1⦌ ⟶ m₁.unop := SimplexCategory.mkHom
          ⟨fun j ↦ if j = 0 then 0 else g.unop.toOrderHom 0, fun a b hab ↦ by
            dsimp only
            split_ifs with ha hb
            · exact le_rfl
            · exact Fin.zero_le _
            · exfalso; fin_cases a <;> fin_cases b <;> simp_all
            · exact le_rfl⟩
        have he : B₀.toSSet.Edge
            (B₀.toSSet.map (SimplexCategory.const ⦋0⦌ m₁.unop 0).op x)
            (B₀.toSSet.map (SimplexCategory.const ⦋0⦌ m₁.unop (g.unop.toOrderHom 0)).op x) :=
          Edge.mk (B₀.toSSet.map α.op x)
            (by
              change B₀.toSSet.map (SimplexCategory.δ 1).op (B₀.toSSet.map α.op x) = _
              rw [← comp_apply, ← B₀.toSSet.map_comp, ← op_comp]
              have hhom : SimplexCategory.δ 1 ≫ α = SimplexCategory.const ⦋0⦌ m₁.unop 0 := by
                ext i; fin_cases i; rfl
              rw [hhom])
            (by
              change B₀.toSSet.map (SimplexCategory.δ 0).op (B₀.toSSet.map α.op x) = _
              rw [← comp_apply, ← B₀.toSSet.map_comp, ← op_comp]
              have hhom : SimplexCategory.δ 0 ≫ α =
                  SimplexCategory.const ⦋0⦌ m₁.unop (g.unop.toOrderHom 0) := by
                ext i; fin_cases i; rfl
              rw [hhom])
        exact (π₀.sound he).symm }
  have : B₁.toSSet.Finite := finite_of_mono B₁.ι
  -- Every point `y : |B₀|` in the path component of `H₀ (0, 0)` lies in `range |B₁.ι|`.
  have hB₁_hit : ∀ y : |B₀|,
      B₀.toSSet.π₀EquivZerothHomotopy.symm (.mk y) = c₀ → y ∈ Set.range (toTop.map B₁.ι) := by
    intro y hy
    obtain ⟨σ, w, rfl⟩ := exists_toTopObjMk_nonDegenerate B₀.toSSet y
    have hσ_mem : σ.simplex ∈ B₁.obj (op ⦋σ.dim⦌) := by
      change π₀.mk (B₀.toSSet.map (SimplexCategory.const ⦋0⦌ ⦋σ.dim⦌ 0).op σ.simplex) = c₀
      let v : B₀.toSSet _⦋0⦌ :=
        B₀.toSSet.map (SimplexCategory.const ⦋0⦌ ⦋σ.dim⦌ 0).op σ.simplex
      have hjoined : Joined (toTopPoint v) (toTopObjMk σ.simplex w) := by
        have hv : toTop.map (yonedaEquiv.symm σ.simplex)
            (toTopPoint (stdSimplex.obj₀Equiv.symm (0 : Fin (σ.dim + 1)))) = toTopPoint v := by
          rw [toTop_map_toTopPoint]; congr 1
        have hw : toTop.map (yonedaEquiv.symm σ.simplex) (⦋σ.dim⦌.toTopHomeo.symm w) =
            toTopObjMk σ.simplex w := toTop_map_yonedaEquiv_symm σ.simplex w
        rw [← hv, ← hw]
        exact (PathConnectedSpace.joined _ _).map
          (toTop.map (yonedaEquiv.symm σ.simplex)).hom.continuous
      have hmk : (ZerothHomotopy.mk (toTopPoint v) : ZerothHomotopy |B₀|) =
          ZerothHomotopy.mk (toTopObjMk σ.simplex w) := ZerothHomotopy.sound hjoined.somePath
      rw [← hy, ← hmk, ← π₀EquivZerothHomotopy_mk, Equiv.symm_apply_apply]
    refine ⟨toTopObjMk (⟨σ.simplex, hσ_mem⟩ : B₁.toSSet _⦋σ.dim⦌) w, ?_⟩
    rw [toTop_map_toTopObjMk]; rfl
  have hH₀_in_B₁ : ∀ t, H₀ t ∈ Set.range (toTop.map B₁.ι) := fun t ↦ by
    apply hB₁_hit
    have hjoin : Joined (H₀ (0, fun _ ↦ 0)) (H₀ t) :=
      ⟨{ toFun s := H₀ (s * t.1, fun i ↦ s * t.2 i)
         continuous_toFun := H₀.continuous.comp
           ((continuous_id.mul continuous_const).prodMk
             (continuous_pi fun _ ↦ continuous_id.mul continuous_const))
         source' := by simp
         target' := by simp }⟩
    exact congrArg B₀.toSSet.π₀EquivZerothHomotopy.symm
      (ZerothHomotopy.sound hjoin.somePath).symm
  -- Factor `H₀` continuously through `|B₁|`.
  have hB₁_emb : Topology.IsClosedEmbedding (toTop.map B₁.ι) :=
    isClosedEmbedding_toTop_map_of_mono B₁.ι
  let H₁_fun : unitInterval × (Fin n → unitInterval) → |B₁| := fun t ↦ (hH₀_in_B₁ t).choose
  have hH₁_spec : ∀ t, toTop.map B₁.ι (H₁_fun t) = H₀ t := fun t ↦ (hH₀_in_B₁ t).choose_spec
  have hH₁_cont : Continuous H₁_fun := by
    rw [hB₁_emb.isInducing.continuous_iff]
    exact H₀.continuous.congr fun t ↦ (hH₁_spec t).symm
  let H₁ : C(unitInterval × (Fin n → unitInterval), |B₁|) := ⟨H₁_fun, hH₁_cont⟩
  -- Pull back `p` along `j := B₁.ι ≫ B₀.ι : B₁ ⟶ B`.
  let j : (B₁ : SSet.{u}) ⟶ B := B₁.ι ≫ B₀.ι
  let E₁ : SSet.{u} := pullback p j
  let p₁ : E₁ ⟶ B₁ := pullback.snd p j
  have hpb₁ : IsPullback (pullback.fst p j) p₁ p j := IsPullback.of_hasPullback p j
  have : IsMinimalFibration p₁ := IsMinimalFibration.of_isPullback hpb₁
  -- Factor `f` continuously through `|E₁|` using `toTopPullbackHomeo p j`.
  let hPB₁ := toTopPullbackHomeo p j
  let f₁ : C(Fin n → unitInterval, |E₁|) :=
    ⟨fun y ↦ hPB₁.symm ⟨(f y, H₁ (0, y)), by
      change toTop.map p (f y) = toTop.map (B₁.ι ≫ B₀.ι) (H₁_fun (0, y))
      rw [← hH y, toTop.map_comp, ConcreteCategory.comp_apply, hH₁_spec]
      exact (hH₀_spec (0, y)).symm⟩,
      by exact hPB₁.symm.continuous.comp (Continuous.subtype_mk
        (f.continuous.prodMk (H₁.continuous.comp (continuous_const.prodMk continuous_id))) _)⟩
  have hf₁_p : ∀ y, toTop.map p₁ (f₁ y) = H₁ (0, y) := fun y ↦ by
    have h1 := toTopPullbackHomeo_apply p j (f₁ y)
    dsimp only [f₁, hPB₁, ContinuousMap.coe_mk] at h1
    rw [Homeomorph.apply_symm_apply] at h1
    exact (congrArg Prod.snd h1).symm
  have hf₁_fst : ∀ y, toTop.map (pullback.fst p j) (f₁ y) = f y := fun y ↦ by
    have h1 := toTopPullbackHomeo_apply p j (f₁ y)
    dsimp only [f₁, hPB₁, ContinuousMap.coe_mk] at h1
    rw [Homeomorph.apply_symm_apply] at h1
    exact (congrArg Prod.fst h1).symm
  -- Pick a base vertex `v₁ : B₁ _⦋0⦌` (using `H₁ (0, 0) : |B₁|`) and show all fibers of `p₁`
  -- are isomorphic to `F := fiber p₁ v₁`.
  obtain ⟨σ₁, _, _⟩ := exists_toTopObjMk_nonDegenerate B₁.toSSet (H₁ (0, fun _ ↦ 0))
  let v₁ : B₁.toSSet _⦋0⦌ := B₁.toSSet.map (SimplexCategory.const ⦋0⦌ ⦋σ₁.dim⦌ 0).op σ₁.simplex
  let F : SSet.{u} := fiber p₁ v₁
  have hF_all : ∀ v : B₁.toSSet _⦋0⦌, Nonempty ((fiber p₁ v : SSet.{u}) ≅ F) := by
    intro v
    have hv_eq : π₀.mk (B₁.ι.app (op ⦋0⦌) v) = π₀.mk (B₁.ι.app (op ⦋0⦌) v₁) := by
      have h1 : π₀.mk (B₀.toSSet.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v.1) = c₀ := v.2
      have h2 : π₀.mk (B₀.toSSet.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v₁.1) = c₀ := v₁.2
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      rw [hid, op_id, B₀.toSSet.map_id, types_id_apply] at h1 h2
      exact h1.trans h2.symm
    have hπ₀_B : π₀.mk (j.app (op ⦋0⦌) v) = π₀.mk (j.app (op ⦋0⦌) v₁) := by
      have := congrArg (mapπ₀ B₀.ι) hv_eq
      simpa [j, mapπ₀_mk] using this
    obtain ⟨e_B⟩ := fiber_iso_of_π₀_eq p hπ₀_B
    have hfib_pb : ∀ w : B₁.toSSet _⦋0⦌,
        Nonempty ((fiber p₁ w : SSet.{u}) ≅ fiber p (j.app (op ⦋0⦌) w)) := fun w ↦ by
      have h1 := fiber.isPullback p₁ w
      have h2 := fiber.isPullback p (j.app (op ⦋0⦌) w)
      have hc : const (X := (Δ[0] : SSet.{u})) w ≫ j = const (j.app (op ⦋0⦌) w) := const_comp _ _
      have h3 : IsPullback ((fiber p₁ w).ι ≫ pullback.fst p j)
          (stdSimplex.isTerminalObj₀.from _) p (const (j.app (op ⦋0⦌) w)) := by
        rw [← hc]; exact h1.paste_horiz hpb₁
      exact ⟨IsPullback.isoIsPullback _ _ h3 h2⟩
    obtain ⟨e1⟩ := hfib_pb v
    obtain ⟨e2⟩ := hfib_pb v₁
    exact ⟨e1.trans (e_B.trans e2.symm)⟩
  have hF_emp : IsEmpty |F| → IsEmpty |E₁| := fun hFemp ↦
    ⟨fun e ↦ by
      obtain ⟨τ, _, _⟩ := exists_toTopObjMk_nonDegenerate E₁ e
      let ve : E₁ _⦋0⦌ := E₁.map (SimplexCategory.const ⦋0⦌ ⦋τ.dim⦌ 0).op τ.simplex
      let vb : B₁.toSSet _⦋0⦌ := p₁.app (op ⦋0⦌) ve
      obtain ⟨ef⟩ := hF_all vb
      have hve_mem : ve ∈ (fiber p₁ vb).obj (op ⦋0⦌) := by
        rw [mem_fiber_iff]
        have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
        rw [show (unop (op ⦋0⦌)).const ⦋0⦌ 0 = 𝟙 ⦋0⦌ from hid, op_id, B₁.toSSet.map_id]; rfl
      exact hFemp.false (toTopPoint (ef.hom.app (op ⦋0⦌) ⟨ve, hve_mem⟩))⟩
  -- Step 3: apply `hasHomotopyLiftingProperty_cube_of_exists_trivialization` to `|p₁|`!
  have htriv : ∀ b : |B₁|, ∃ e : Bundle.Trivialization |F| (toTop.map p₁), b ∈ e.baseSet := by
    intro b
    obtain ⟨U, hU, hbU, φ, hφ⟩ := exists_open_homeo_of_finite_aux (Nat.card B₁.toSSet.N) p₁
      rfl hF_all b
    let t := trivializationOfOpenHomeo p₁ hF_emp U hU b hbU φ hφ
    exact ⟨t.1, t.2⟩
  obtain ⟨G₁, hG₁p, hG₁0⟩ := TauCeti.hasHomotopyLiftingProperty_cube_of_exists_trivialization
    htriv (Fin n) f₁ H₁ (fun y ↦ (hf₁_p y).symm)
  -- Push `G₁` back to `|E|` along `toTop.map (pullback.fst p j)`.
  refine ⟨⟨fun t ↦ toTop.map (pullback.fst p j) (G₁ t),
      (toTop.map (pullback.fst p j)).hom.continuous.comp G₁.continuous⟩,
    funext fun t ↦ ?_, fun y ↦ ?_⟩
  · change toTop.map p (toTop.map (pullback.fst p j) (G₁ t)) = H t
    rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, hpb₁.w, toTop.map_comp,
      ConcreteCategory.comp_apply]
    have hp1 : toTop.map p₁ (G₁ t) = H₁ t := congrFun hG₁p t
    rw [hp1, toTop.map_comp, ConcreteCategory.comp_apply]
    change toTop.map B₀.ι (toTop.map B₁.ι (H₁_fun t)) = H t
    rw [hH₁_spec]
    exact hH₀_spec t
  · change toTop.map (pullback.fst p j) (G₁ (0, y)) = f y
    rw [hG₁0 y, hf₁_fst]

/-- **Right Properness of Kan Fibrations (general pullback square)**: in any pullback square
`IsPullback f' p' p f` where `p : E ⟶ B` is a Kan fibration and `f : Y ⟶ B` is a weak equivalence,
the pulled-back map `f' : E' ⟶ E` is a weak equivalence. -/
theorem weakEquivalence_of_isPullback_of_fibration {E' Y E B : SSet.{u}}
    {f' : E' ⟶ E} {p' : E' ⟶ Y} {p : E ⟶ B} {f : Y ⟶ B}
    (hpb : IsPullback f' p' p f) [Fibration p] [WeakEquivalence f] :
    WeakEquivalence f' := by
  -- Step 1: pass to a minimal subfibration `M.ι ≫ p` of `p` with fiberwise deformation retract.
  obtain ⟨M, r, H, hmin, hMr, hH₀, hH₁, _, hHp⟩ := sf_ex_minimalSubfib p
  have : IsMinimalFibration (M.ι ≫ p) := hmin
  let E'_M : SSet.{u} := pullback (M.ι ≫ p) f
  let f'_M : E'_M ⟶ M := pullback.fst (M.ι ≫ p) f
  let p'_M : E'_M ⟶ Y := pullback.snd (M.ι ≫ p) f
  have hpb_M : IsPullback f'_M p'_M (M.ι ≫ p) f := IsPullback.of_hasPullback (M.ι ≫ p) f
  have : IsMinimalFibration p'_M := IsMinimalFibration.of_isPullback hpb_M
  -- Induce the deformation retraction `E'_M ↪ E'` over `Y` by pullback along `f`.
  let i' : E'_M ⟶ E' := hpb.lift (f'_M ≫ M.ι) p'_M (by rw [Category.assoc, hpb_M.w])
  have hrp : r ≫ M.ι ≫ p = p := by
    rw [← Category.assoc, ← hH₁, Category.assoc, hHp, ι₁_fst_assoc]
  let r' : E' ⟶ E'_M := pullback.lift (f' ≫ r) p' (by rw [Category.assoc, hrp, hpb.w])
  have hir' : i' ≫ r' = 𝟙 E'_M := by
    apply pullback.hom_ext
    · simp [i', r', f'_M, hMr]
    · simp [i', r', p'_M]
  let H' : E' ⊗ Δ[1] ⟶ E' :=
    hpb.lift (f' ▷ Δ[1] ≫ H) (fst E' Δ[1] ≫ p') (by
      rw [Category.assoc, hHp, whiskerRight_fst_assoc, hpb.w, Category.assoc])
  have hH'₀ : ι₀ ≫ H' = 𝟙 E' := hpb.hom_ext
    (by simp [H', ι₀_comp_assoc, hH₀]) (by simp [H', ι₀_fst_assoc])
  have hH'₁ : ι₁ ≫ H' = r' ≫ i' := hpb.hom_ext
    (by simp [H', i', r', f'_M, ι₁_comp_assoc, hH₁])
    (by simp [H', i', r', p'_M, ι₁_fst_assoc])
  have hWE_i' : WeakEquivalence i' :=
    weakEquivalence_of_deformRetract i' r' hir' (.mk' H' hH'₀ hH'₁)
  have hWE_M : WeakEquivalence M.ι :=
    weakEquivalence_of_deformRetract M.ι r hMr (.mk' H hH₀ hH₁)
  -- By 2-out-of-3 on `i' ≫ f' = f'_M ≫ M.ι`, it suffices to prove `WeakEquivalence f'_M`!
  have hcomm : i' ≫ f' = f'_M ≫ M.ι := hpb.lift_fst _ _ _
  suffices WeakEquivalence f'_M by
    have hcomp : WeakEquivalence (f'_M ≫ M.ι) := inferInstance
    rw [← hcomm] at hcomp
    exact (weakEquivalence_iff f').2
      ((weakEquivalences SSet.{u}).of_precomp i' f' (mem_weakEquivalences i')
        (mem_weakEquivalences (i' ≫ f')))
  -- Step 2: apply `TauCeti.TopCat.isWeakHomotopyEquivalence_of_commSq` to the Serre fibrations
  -- `|p'_M|` and `|M.ι ≫ p|`!
  rw [modelCategoryQuillen.weakEquivalence_iff]
  have hp_serre := serreFibrations_toTop_of_isMinimalFibration (M.ι ≫ p)
  have hp'_serre := serreFibrations_toTop_of_isMinimalFibration p'_M
  have hf_whe : (toTop.map f).hom.IsWeakHomotopyEquivalence :=
    (modelCategoryQuillen.weakEquivalence_iff f).1 ‹_›
  let sq : CommSq (toTop.map f'_M) (toTop.map p'_M) (toTop.map (M.ι ≫ p)) (toTop.map f) :=
    ⟨by rw [← toTop.map_comp, ← toTop.map_comp, hpb_M.w]⟩
  refine TauCeti.TopCat.isWeakHomotopyEquivalence_of_commSq hp'_serre hp_serre sq hf_whe fun y ↦ ?_
  -- Step 3: show `sq.fiberMap y` is a homeomorphism by pulling back along a simplex `σ : Δ[m] ⟶ Y`
  -- hitting `y` (using `toTopPullbackHomeo` on the finite simplicial set `Δ[m]`).
  obtain ⟨τ, w, hw⟩ := exists_toTopObjMk_nonDegenerate Y y
  let σ : (Δ[τ.dim] : SSet.{u}) ⟶ Y := yonedaEquiv.symm τ.simplex
  let z₀ : |(Δ[τ.dim] : SSet.{u})| := ⦋τ.dim⦌.toTopHomeo.symm w
  have hz₀ : toTop.map σ z₀ = y := (toTop_map_yonedaEquiv_symm τ.simplex w).trans hw
  -- `pullback p'_M σ ≅ pullback (M.ι ≫ p) (σ ≫ f)` over `Δ[τ.dim]`!
  let P₁ : SSet.{u} := pullback p'_M σ
  let P₂ : SSet.{u} := pullback (M.ι ≫ p) (σ ≫ f)
  have hpb₁ : IsPullback (pullback.fst p'_M σ ≫ f'_M) (pullback.snd p'_M σ) (M.ι ≫ p) (σ ≫ f) :=
    (IsPullback.of_hasPullback p'_M σ).paste_horiz hpb_M
  let eP : P₁ ≅ P₂ := hpb₁.isoPullback
  let hP₁ := toTopPullbackHomeo p'_M σ
  let hP₂ := toTopPullbackHomeo (M.ι ≫ p) (σ ≫ f)
  have hcomp_fib : ∀ (a : |E'_M|) (ha : toTop.map p'_M a = y),
      (hP₂ (toTop.map eP.hom (hP₁.symm ⟨(a, z₀), ha.trans hz₀.symm⟩))).1 =
        (toTop.map f'_M a, z₀) := by
    intro a ha
    rw [toTopPullbackHomeo_apply]
    set x := hP₁.symm ⟨(a, z₀), ha.trans hz₀.symm⟩
    have hx := toTopPullbackHomeo_apply p'_M σ x
    rw [Homeomorph.apply_symm_apply] at hx
    have hx1 : toTop.map (pullback.fst p'_M σ) x = a := (congrArg Prod.fst hx).symm
    have hx2 : toTop.map (pullback.snd p'_M σ) x = z₀ := (congrArg Prod.snd hx).symm
    ext
    · change toTop.map (pullback.fst (M.ι ≫ p) (σ ≫ f)) (toTop.map eP.hom x) = toTop.map f'_M a
      rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, IsPullback.isoPullback_hom_fst,
        toTop.map_comp, ConcreteCategory.comp_apply, hx1]
    · change toTop.map (pullback.snd (M.ι ≫ p) (σ ≫ f)) (toTop.map eP.hom x) = z₀
      rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, IsPullback.isoPullback_hom_snd, hx2]
  -- Construct a homeomorphism `(toTop.map p'_M).fiber y ≃ₜ (toTop.map (M.ι ≫ p)).fiber (|f| y)`
  -- agreeing with `sq.fiberMap y`.
  let ψ : (toTop.map p'_M).fiber y ≃ₜ (toTop.map (M.ι ≫ p)).fiber (toTop.map f y) :=
    { toFun u := ⟨toTop.map f'_M u.1, by
        change toTop.map (M.ι ≫ p) (toTop.map f'_M u.1) = toTop.map f y
        rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, hpb_M.w,
          toTop.map_comp, ConcreteCategory.comp_apply]
        exact congrArg (toTop.map f) (Set.mem_singleton_iff.1 u.2)⟩
      invFun v :=
        let x := toTop.map eP.inv (hP₂.symm ⟨(v.1, z₀), by
          rw [Set.mem_singleton_iff.1 v.2, toTop.map_comp, ConcreteCategory.comp_apply, hz₀]⟩)
        ⟨toTop.map (pullback.fst p'_M σ) x, by
          change toTop.map p'_M (toTop.map (pullback.fst p'_M σ) x) = y
          rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, pullback.condition,
            toTop.map_comp, ConcreteCategory.comp_apply]
          have hx2 : toTop.map (pullback.snd p'_M σ) x = z₀ := by
            have h2 := toTopPullbackHomeo_apply (M.ι ≫ p) (σ ≫ f)
              (hP₂.symm ⟨(v.1, z₀), by
                rw [Set.mem_singleton_iff.1 v.2, toTop.map_comp, ConcreteCategory.comp_apply,
                  hz₀]⟩)
            rw [Homeomorph.apply_symm_apply] at h2
            change toTop.map (pullback.snd p'_M σ) (toTop.map eP.inv _) = z₀
            rw [← ConcreteCategory.comp_apply, ← toTop.map_comp]
            have hinv : eP.inv ≫ pullback.snd p'_M σ = pullback.snd (M.ι ≫ p) (σ ≫ f) := by
              rw [Iso.inv_comp_eq]; exact (IsPullback.isoPullback_hom_snd hpb₁).symm
            rw [hinv]; exact (congrArg Prod.snd h2).symm
          rw [hx2, hz₀]⟩
      left_inv u := by
        apply Subtype.ext
        dsimp only
        have h1 := hcomp_fib u.1 (Set.mem_singleton_iff.1 u.2)
        have hsub : ∀ hmem, hP₂.symm ⟨(toTop.map f'_M u.1, z₀), hmem⟩ =
            toTop.map eP.hom (hP₁.symm ⟨(u.1, z₀), (Set.mem_singleton_iff.1 u.2).trans hz₀.symm⟩) :=
          fun _ ↦ hP₂.injective (Subtype.ext (by rw [Homeomorph.apply_symm_apply, h1]))
        rw [hsub, ← ConcreteCategory.comp_apply, ← toTop.map_comp,
          ← ConcreteCategory.comp_apply, ← toTop.map_comp, Iso.hom_inv_id_assoc]
        have hx := toTopPullbackHomeo_apply p'_M σ
          (hP₁.symm ⟨(u.1, z₀), (Set.mem_singleton_iff.1 u.2).trans hz₀.symm⟩)
        rw [Homeomorph.apply_symm_apply] at hx
        exact (congrArg Prod.fst hx).symm
      right_inv v := by
        apply Subtype.ext
        dsimp only
        rw [← ConcreteCategory.comp_apply, ← toTop.map_comp, ← ConcreteCategory.comp_apply,
          ← toTop.map_comp]
        have hinv : eP.inv ≫ pullback.fst p'_M σ ≫ f'_M = pullback.fst (M.ι ≫ p) (σ ≫ f) := by
          rw [Iso.inv_comp_eq]; exact (IsPullback.isoPullback_hom_fst hpb₁).symm
        rw [hinv]
        have h2 := toTopPullbackHomeo_apply (M.ι ≫ p) (σ ≫ f) (hP₂.symm ⟨(v.1, z₀), by
          rw [Set.mem_singleton_iff.1 v.2, toTop.map_comp, ConcreteCategory.comp_apply, hz₀]⟩)
        rw [Homeomorph.apply_symm_apply] at h2
        exact (congrArg Prod.fst h2).symm
      continuous_toFun := by
        exact ((toTop.map f'_M).hom.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        exact ((toTop.map (pullback.fst p'_M σ)).hom.continuous.comp
          ((toTop.map eP.inv).hom.continuous.comp
            (hP₂.symm.continuous.comp (Continuous.subtype_mk
              (continuous_subtype_val.prodMk continuous_const) _)))).subtype_mk _ }
  have hψ_eq : sq.fiberMap y = (TopCat.isoOfHomeo ψ).hom := by
    ext u; exact sq.fiberMap_apply_coe y u
  rw [hψ_eq]
  exact (TauCeti.TopCat.mem_weakEquivalences_iff _).1
    (TauCeti.TopCat.weakEquivalences.of_isIso _)

/-- **Right Properness of Kan Fibrations (canonical pullback)**: the pullback `pullback.fst p f`
of a weak equivalence `f : Y ⟶ B` along a Kan fibration `p : E ⟶ B` is a weak equivalence. -/
theorem weakEquivalence_pullback_fst_of_fibration {E B Y : SSet.{u}} (p : E ⟶ B) (f : Y ⟶ B)
    [Fibration p] [WeakEquivalence f] :
    WeakEquivalence (pullback.fst p f) :=
  weakEquivalence_of_isPullback_of_fibration (IsPullback.of_hasPullback p f)

end SerreAndRightProperness

end SSet
