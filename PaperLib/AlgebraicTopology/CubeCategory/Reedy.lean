module

public import PaperLib.AlgebraicTopology.CubeCategory.Kan

/-!
# Eilenberg–Zilber Cell Decomposition and Reedy Natural Sections

This module develops Eilenberg–Zilber skeletal cell decomposition in `CategoryTheory.CubeSet`
and the Reedy trivial-fibration natural section theorem (including its relative normalized
form extending prescribed natural sections on morphism-closed subcollections).

## Main declarations

* `CategoryTheory.CubeSet.IsNonDegen`, `CategoryTheory.CubeSet.exists_ezDecomp`,
  `CategoryTheory.CubeSet.ezDecomp_unique`:
  unique Eilenberg–Zilber decomposition of cells into non-degenerate cells and degeneracies.
* `CategoryTheory.CubeSet.exists_section_of_reedyLift_rel`,
  `CategoryTheory.CubeSet.exists_section_of_reedyLift`:
  Reedy trivial-fibration natural section theorem and relative normalized section theorem.
-/

public section

universe u

namespace CategoryTheory

open Opposite

namespace CubeSet

private def cubeCast {a b : Nat} (h : a = b) : Cube.mk a ⟶ Cube.mk b := by
  subst h; exact 𝟙 (Cube.mk a)

private lemma cubeCast_refl (a : Nat) (h : a = a) : cubeCast h = 𝟙 (Cube.mk a) := rfl

private lemma map_id_op {X : CubeSet.{u}} (c : Cube) (x : X.obj (op c)) :
    X.map (op (𝟙 c)) x = x :=
  ConcreteCategory.congr_hom (X.map_id (op c)) x

private lemma map_comp_op {X : CubeSet.{u}} {a b c : Cube} (f : a ⟶ b) (g : b ⟶ c)
    (x : X.obj (op c)) :
    X.map (op f) (X.map (op g) x) = X.map (op (f ≫ g)) x := by
  rw [← Functor.map_comp_apply]
  rfl

/-! ### 1. Eilenberg–Zilber Cell Decomposition -/

/-- A `d`-cell `b` of a cubical set `B` is *non-degenerate* if it does not factor through any
degeneracy `σ : Cube.mk d ⟶ Cube.mk d'` with `d' < d`. -/
def IsNonDegen (B : CubeSet.{u}) {d : Nat} (b : B.obj (op (Cube.mk d))) : Prop :=
  ∀ {d' : Nat} (σ : Cube.mk d ⟶ Cube.mk d'), Cube.IsDegen σ →
    ∀ w : B.obj (op (Cube.mk d')), d' < d → b ≠ B.map (op σ) w

/-- Every `m`-cell in a cubical set `B` factors as `B.map (op σ) b₀` for some degeneracy
`σ : Cube.mk m ⟶ Cube.mk d` (`d ≤ m`) and non-degenerate `d`-cell `b₀`. -/
theorem exists_ezDecomp (B : CubeSet.{u}) (m : Nat) (b : B.obj (op (Cube.mk m))) :
    ∃ (d : Nat) (_ : d ≤ m) (σ : Cube.mk m ⟶ Cube.mk d),
      Cube.IsDegen σ ∧
        ∃ b₀ : B.obj (op (Cube.mk d)), IsNonDegen B b₀ ∧ b = B.map (op σ) b₀ := by
  classical
  let P : Nat → Prop := fun d =>
    ∃ (σ : Cube.mk m ⟶ Cube.mk d) (b₀ : B.obj (op (Cube.mk d))),
      Cube.IsDegen σ ∧ b = B.map (op σ) b₀
  have hPm : P m := ⟨𝟙 (Cube.mk m), b, Cube.isDegen_id _, (map_id_op _ b).symm⟩
  let d := Nat.find ⟨m, hPm⟩
  obtain ⟨σ, b₀, hσ, hb⟩ := Nat.find_spec ⟨m, hPm⟩
  refine ⟨d, Nat.find_le hPm, σ, hσ, b₀, ?_, hb⟩
  intro d' τ hτ w hd' hbw
  exact Nat.find_min ⟨m, hPm⟩ hd'
    ⟨σ ≫ τ, w, Cube.isDegen_comp hσ hτ, by rw [hb, hbw, map_comp_op]⟩

private lemma isDegen_comp_eqToHom {a b c : Cube} {σ : a ⟶ b} (hσ : Cube.IsDegen σ)
    (h : b = c) : Cube.IsDegen (σ ≫ eqToHom h) := by
  subst h
  simpa using hσ

private lemma isFace_eqToHom_comp {a b c : Cube} {δ : b ⟶ c} (hδ : Cube.IsFace δ)
    (h : a = b) : Cube.IsFace (eqToHom h ≫ δ) := by
  subst h
  simpa using hδ

private lemma ez_dim_le {B : CubeSet.{u}} {m d₁ d₂ : Nat}
    {σ₁ : Cube.mk m ⟶ Cube.mk d₁} (hσ₁ : Cube.IsDegen σ₁)
    {b₁ : B.obj (op (Cube.mk d₁))} (hb₁ : IsNonDegen B b₁)
    {σ₂ : Cube.mk m ⟶ Cube.mk d₂}
    {b₂ : B.obj (op (Cube.mk d₂))} (heq : B.map (op σ₁) b₁ = B.map (op σ₂) b₂) :
    d₁ ≤ d₂ ∧
      ∀ δ : Cube.mk d₁ ⟶ Cube.mk m, δ ≫ σ₁ = 𝟙 (Cube.mk d₁) →
        (Cube.ezMid (δ ≫ σ₂)).dim = d₁ := by
  have hmid : ∀ δ : Cube.mk d₁ ⟶ Cube.mk m, δ ≫ σ₁ = 𝟙 (Cube.mk d₁) →
      (Cube.ezMid (δ ≫ σ₂)).dim = d₁ := by
    intro δ hδσ₁
    let φ : Cube.mk d₁ ⟶ Cube.mk d₂ := δ ≫ σ₂
    have hle : (Cube.ezMid φ).dim ≤ d₁ := (Cube.isDegen_degenPart φ).dim_le
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    have hfac : φ = Cube.degenPart φ ≫ Cube.facePart φ :=
      (Cube.degenPart_comp_facePart φ).symm
    have h1 : b₁ = B.map (op (δ ≫ σ₁)) b₁ := by rw [hδσ₁, map_id_op]
    have h2 : B.map (op φ) b₂ =
        B.map (op (Cube.degenPart φ)) (B.map (op (Cube.facePart φ)) b₂) := by
      have hsub := congrArg (fun ψ => B.map (op ψ) b₂) hfac
      exact hsub.trans (map_comp_op (Cube.degenPart φ) (Cube.facePart φ) b₂).symm
    have hb1eq : b₁ = B.map (op (Cube.degenPart φ)) (B.map (op (Cube.facePart φ)) b₂) := by
      calc b₁ = B.map (op (δ ≫ σ₁)) b₁ := h1
        _ = B.map (op δ) (B.map (op σ₁) b₁) := (map_comp_op δ σ₁ b₁).symm
        _ = B.map (op δ) (B.map (op σ₂) b₂) := by rw [heq]
        _ = B.map (op φ) b₂ := map_comp_op δ σ₂ b₂
        _ = B.map (op (Cube.degenPart φ)) (B.map (op (Cube.facePart φ)) b₂) := h2
    exact hb₁ (Cube.degenPart φ) (Cube.isDegen_degenPart φ)
      (B.map (op (Cube.facePart φ)) b₂) hlt hb1eq
  obtain ⟨δ₀, _, hδ₀⟩ := hσ₁.exists_section
  exact ⟨hmid δ₀ hδ₀ ▸ (Cube.isFace_facePart (δ₀ ≫ σ₂)).dim_le, hmid⟩

/-- Uniqueness of the Eilenberg–Zilber cell decomposition `b = B.map (op σ) b₀`. -/
theorem ezDecomp_unique {B : CubeSet.{u}} {m d₁ d₂ : Nat}
    {σ₁ : Cube.mk m ⟶ Cube.mk d₁} (hσ₁ : Cube.IsDegen σ₁)
    {b₁ : B.obj (op (Cube.mk d₁))} (hb₁ : IsNonDegen B b₁)
    {σ₂ : Cube.mk m ⟶ Cube.mk d₂} (hσ₂ : Cube.IsDegen σ₂)
    {b₂ : B.obj (op (Cube.mk d₂))} (hb₂ : IsNonDegen B b₂)
    (heq : B.map (op σ₁) b₁ = B.map (op σ₂) b₂) :
    ∃ hd : d₁ = d₂,
      σ₁ ≫ eqToHom (congrArg Cube.mk hd) = σ₂ ∧
      B.map (op (eqToHom (congrArg Cube.mk hd.symm))) b₁ = b₂ := by
  classical
  obtain ⟨h12, hmid⟩ := ez_dim_le hσ₁ hb₁ heq
  obtain ⟨h21, _⟩ := ez_dim_le hσ₂ hb₂ heq.symm
  obtain rfl : d₁ = d₂ := le_antisymm h12 h21
  have hcomp_id : ∀ δ : Cube.mk d₁ ⟶ Cube.mk m, δ ≫ σ₁ = 𝟙 _ → δ ≫ σ₂ = 𝟙 _ := by
    intro δ hδ
    have hm : Cube.ezMid (δ ≫ σ₂) = Cube.mk d₁ := Cube.ext (hmid δ hδ)
    have hd : Cube.degenPart (δ ≫ σ₂) ≫ eqToHom hm = 𝟙 _ :=
      (isDegen_comp_eqToHom (Cube.isDegen_degenPart (δ ≫ σ₂)) hm).eq_id_of_dim_eq
    have hf : eqToHom hm.symm ≫ Cube.facePart (δ ≫ σ₂) = 𝟙 _ :=
      (isFace_eqToHom_comp (Cube.isFace_facePart (δ ≫ σ₂)) hm.symm).eq_id_of_dim_eq
    calc
      δ ≫ σ₂ = Cube.degenPart (δ ≫ σ₂) ≫ Cube.facePart (δ ≫ σ₂) :=
          (Cube.degenPart_comp_facePart _).symm
      _ = (Cube.degenPart (δ ≫ σ₂) ≫ eqToHom hm) ≫
            (eqToHom hm.symm ≫ Cube.facePart (δ ≫ σ₂)) := by simp
      _ = 𝟙 _ := by rw [hd, hf, Category.comp_id]
  obtain ⟨δ₀, _, hδ₀⟩ := hσ₁.exists_section
  have hb_eq : b₁ = b₂ := by
    have h1 : b₁ = B.map (op (δ₀ ≫ σ₁)) b₁ := by rw [hδ₀, map_id_op]
    have h2 : B.map (op (δ₀ ≫ σ₂)) b₂ = b₂ := by rw [hcomp_id δ₀ hδ₀, map_id_op]
    rw [h1, ← map_comp_op, heq, map_comp_op, h2]
  choose f₁ hf₁ using hσ₁
  choose f₂ hf₂ using hσ₂
  have hf₁_mono : StrictMono f₁ := fun _ _ hi => σ₁.mono hi (hf₁ _) (hf₁ _)
  let δ : Cube.mk d₁ ⟶ Cube.mk m :=
    { toFun := fun k => if hk : ∃ i, f₁ i = k then Sum.inl hk.choose else Sum.inr false
      mono := fun {k₁ k₂ i₁ i₂} hk h₁ h₂ => by
        split_ifs at h₁ with hk₁
        · simp only [Sum.inl.injEq] at h₁
          split_ifs at h₂ with hk₂
          · simp only [Sum.inl.injEq] at h₂
            by_contra hle
            have hfk := hf₁_mono.monotone (le_of_not_gt hle)
            have hi₁ : f₁ i₁ = k₁ := h₁ ▸ hk₁.choose_spec
            have hi₂ : f₁ i₂ = k₂ := h₂ ▸ hk₂.choose_spec
            rw [hi₁, hi₂] at hfk
            exact absurd hk (not_lt_of_ge hfk) }
  have hδ1 : δ ≫ σ₁ = 𝟙 _ := by
    ext i
    simp only [Cube.comp_toFun, hf₁ i, Sum.elim_inl, Cube.id_toFun, δ]
    split_ifs with hk
    · exact congrArg Sum.inl (hf₁_mono.injective hk.choose_spec)
    · exact absurd ⟨i, rfl⟩ hk
  have hδ2 := hcomp_id δ hδ1
  refine ⟨rfl, ?_, (map_id_op (Cube.mk d₁) b₁).trans hb_eq⟩
  simp only [eqToHom_refl, Category.comp_id]
  ext k
  have hk2 := congrArg (fun φ : Cube.mk d₁ ⟶ Cube.mk d₁ => φ.toFun k) hδ2
  simp only [Cube.comp_toFun, hf₂ k, Sum.elim_inl, Cube.id_toFun, δ] at hk2
  split_ifs at hk2 with hk
  · injection hk2 with hk2
    rw [hf₁ k, hf₂ k]
    exact congrArg Sum.inl ((congrArg f₁ hk2.symm).trans hk.choose_spec)

/-! ### 2. Relative Normalized Reedy Trivial-Fibration Sections -/

/-- Every Reedy trivial fibration of cubical sets admits a natural section extending any
prescribed natural section `s₀` on a morphism-closed subcollection `P` of cells. -/
theorem exists_section_of_reedyLift_rel {E B : CubeSet.{u}} (p : E ⟶ B)
    (P : ∀ m : Nat, B.obj (op (Cube.mk m)) → Prop)
    (hP : ∀ {m m' : Nat} (φ : Cube.mk m' ⟶ Cube.mk m) (b : B.obj (op (Cube.mk m))),
      P m b → P m' (B.map (op φ) b))
    (s₀ : ∀ m : Nat, B.obj (op (Cube.mk m)) → E.obj (op (Cube.mk m)))
    (hs₀_sect : ∀ m b, P m b → p.app (op (Cube.mk m)) (s₀ m b) = b)
    (hs₀_nat : ∀ {m m' : Nat} (φ : Cube.mk m' ⟶ Cube.mk m) (b : B.obj (op (Cube.mk m))),
      P m b → E.map (op φ) (s₀ m b) = s₀ m' (B.map (op φ) b))
    (h0 : ∀ b : B.obj (op (Cube.mk 0)), ∃ e : E.obj (op (Cube.mk 0)), p.app (op (Cube.mk 0)) e = b)
    (hsucc : ∀ (m : Nat) (b : B.obj (op (Cube.mk (m + 1)))) (f : Boundary m E),
      (∀ i ε, p.app (op (Cube.mk m)) (f.face i ε) = B.map (op (Cube.face m i ε)) b) →
      ∃ e : E.obj (op (Cube.mk (m + 1))),
        p.app (op (Cube.mk (m + 1))) e = b ∧ ∀ i ε, E.map (op (Cube.face m i ε)) e = f.face i ε) :
    ∃ s : B ⟶ E, s ≫ p = 𝟙 B ∧
      ∀ (m : Nat) (b : B.obj (op (Cube.mk m))), P m b → s.app (op (Cube.mk m)) b = s₀ m b := by
  classical
  let StageType (m : Nat) : Type u :=
    { s : ∀ n ≤ m, B.obj (op (Cube.mk n)) → E.obj (op (Cube.mk n)) //
      (∀ n (hn : n ≤ m) b, p.app (op (Cube.mk n)) (s n hn b) = b) ∧
      (∀ n (hn : n ≤ m) n' (hn' : n' ≤ m) (φ : Cube.mk n' ⟶ Cube.mk n) b,
        E.map (op φ) (s n hn b) = s n' hn' (B.map (op φ) b)) ∧
      (∀ n (hn : n ≤ m) b, P n b → s n hn b = s₀ n b) }
  let sZeroFun : ∀ n ≤ 0, B.obj (op (Cube.mk n)) → E.obj (op (Cube.mk n)) := fun n hn b =>
    let b0 := B.map (op (cubeCast (by omega : 0 = n))) b
    let e0 := if P 0 b0 then s₀ 0 b0 else (h0 b0).choose
    E.map (op (cubeCast (by omega : n = 0))) e0
  have hsZeroFun_rel : ∀ n (hn : n ≤ 0) b, P n b → sZeroFun n hn b = s₀ n b := by
    intro n hn b hP0
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    change E.map (op (𝟙 (Cube.mk 0)))
      (if P 0 (B.map (op (𝟙 (Cube.mk 0))) b) then
        s₀ 0 (B.map (op (𝟙 (Cube.mk 0))) b)
      else (h0 (B.map (op (𝟙 (Cube.mk 0))) b)).choose) = s₀ 0 b
    rw [map_id_op, map_id_op]
    split_ifs
    rfl
  let sZero : StageType 0 :=
    ⟨sZeroFun,
    fun n hn b => by
      obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
      change p.app (op (Cube.mk 0)) (E.map (op (𝟙 (Cube.mk 0)))
        (if P 0 (B.map (op (𝟙 (Cube.mk 0))) b) then
          s₀ 0 (B.map (op (𝟙 (Cube.mk 0))) b)
        else (h0 (B.map (op (𝟙 (Cube.mk 0))) b)).choose)) = b
      rw [map_id_op, map_id_op]
      split_ifs with h
      · exact hs₀_sect 0 b h
      · exact (h0 b).choose_spec,
    fun n hn n' hn' φ b => by
      obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
      obtain rfl : n' = 0 := Nat.eq_zero_of_le_zero hn'
      obtain rfl : φ = 𝟙 (Cube.mk 0) := by ext i; exact Fin.elim0 i
      rw [map_id_op, map_id_op],
    hsZeroFun_rel⟩
  let sSucc : ∀ q (st : StageType q),
      { st' : StageType (q + 1) //
        ∀ n (hnq : n ≤ q) (hn : n ≤ q + 1) b, st'.1 n hn b = st.1 n hnq b } :=
    fun q ⟨sq, sectq, natq, relq⟩ =>
    let bdry (b : B.obj (op (Cube.mk (q + 1)))) : Boundary q E :=
      { face := fun i ε => sq q (le_refl q) (B.map (op (Cube.face q i ε)) b)
        compat := fun {r} hr k₁ k₂ hk ε₁ ε₂ => by
          have h1 := natq q (le_refl q) r (by omega) (faceCast (n := q) (m := r) hr k₁ ε₁)
            (B.map (op (Cube.face q ⟨k₂.val + 1, by omega⟩ ε₂)) b)
          have h2 := natq q (le_refl q) r (by omega) (faceCast (n := q) (m := r) hr k₂ ε₂)
            (B.map (op (Cube.face q ⟨k₁.val, by omega⟩ ε₁)) b)
          dsimp only at h1 h2 ⊢
          rw [h1, h2, map_comp_op, map_comp_op]
          subst hr
          simp only [faceCast_rfl]
          have hf := Cube.face_comp_face hk ε₁ ε₂
          have h1' : (⟨k₂.val + 1, by omega⟩ : Fin (r + 1 + 1)) = k₂.succ := Fin.ext rfl
          have h2' : (⟨k₁.val, by omega⟩ : Fin (r + 1 + 1)) = k₁.castSucc := Fin.ext rfl
          rw [h1', h2', hf] }
    let liftND : B.obj (op (Cube.mk (q + 1))) → E.obj (op (Cube.mk (q + 1))) := fun b =>
      (hsucc q b (bdry b) (fun i ε => sectq q (le_refl q) _)).choose
    have hlift_p : ∀ b, p.app (op (Cube.mk (q + 1))) (liftND b) = b :=
      fun b => (hsucc q b (bdry b) (fun i ε => sectq q (le_refl q) _)).choose_spec.1
    have hlift_face : ∀ b i ε,
        E.map (op (Cube.face q i ε)) (liftND b) =
          sq q (le_refl q) (B.map (op (Cube.face q i ε)) b) :=
      fun b i ε => (hsucc q b (bdry b) (fun i ε => sectq q (le_refl q) _)).choose_spec.2 i ε
    let ezD (b : B.obj (op (Cube.mk (q + 1)))) : Nat :=
      Classical.choose (exists_ezDecomp B (q + 1) b)
    let ezS (b : B.obj (op (Cube.mk (q + 1)))) : Cube.mk (q + 1) ⟶ Cube.mk (ezD b) :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_ezDecomp B (q + 1) b)))
    let ezB (b : B.obj (op (Cube.mk (q + 1)))) : B.obj (op (Cube.mk (ezD b))) :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (exists_ezDecomp B (q + 1) b)))).2
    have hezS_degen : ∀ b, Cube.IsDegen (ezS b) := fun b =>
      (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (exists_ezDecomp B (q + 1) b)))).1
    have hezB_nd : ∀ b, IsNonDegen B (ezB b) := fun b =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (exists_ezDecomp B (q + 1) b)))).2).1
    have hez_eq : ∀ b, b = B.map (op (ezS b)) (ezB b) := fun b =>
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (exists_ezDecomp B (q + 1) b)))).2).2
    let s : ∀ n ≤ q + 1, B.obj (op (Cube.mk n)) → E.obj (op (Cube.mk n)) := fun n hn b =>
      if hnq : n ≤ q then sq n hnq b
      else
        let b' := B.map (op (cubeCast (by omega : q + 1 = n))) b
        if hPb : P (q + 1) b' then
          E.map (op (cubeCast (by omega : n = q + 1))) (s₀ (q + 1) b')
        else
          if hdq : ezD b' ≤ q then
            E.map (op (cubeCast (by omega : n = q + 1) ≫ ezS b')) (sq (ezD b') hdq (ezB b'))
          else
            E.map (op (cubeCast (by omega : n = q + 1))) (liftND b')
    have hs_le : ∀ {n : Nat} (hnq : n ≤ q) (hn : n ≤ q + 1) b,
        s n hn b = sq n hnq b := fun hnq hn b => by
      dsimp only [s]; split_ifs; rfl
    have hs_top : ∀ b, s (q + 1) (le_refl (q + 1)) b =
        if P (q + 1) b then s₀ (q + 1) b else
          if hdq : ezD b ≤ q then E.map (op (ezS b)) (sq (ezD b) hdq (ezB b)) else liftND b := by
      intro b
      dsimp only [s]
      rw [dite_eq_right (fun h => absurd h (by omega)), cubeCast_refl, map_id_op,
        Category.id_comp]
      split_ifs with h1 h2
      · rw [map_id_op]
      · rfl
      · rw [map_id_op]
    have hs_rel : ∀ {n : Nat} (hn : n ≤ q + 1) b, P n b → s n hn b = s₀ n b := by
      intro n hn b hPn
      by_cases hnq : n ≤ q
      · rw [hs_le hnq hn]; exact relq n hnq b hPn
      · obtain rfl : n = q + 1 := by omega
        rw [hs_top b]
        split_ifs
        rfl
    have hs_degen : ∀ {d : Nat} (hd : d ≤ q + 1) (σ : Cube.mk (q + 1) ⟶ Cube.mk d)
        (hσ : Cube.IsDegen σ) (b₀ : B.obj (op (Cube.mk d))) (hb₀ : IsNonDegen B b₀)
        (hnP : ¬ P d b₀),
        s (q + 1) (le_refl (q + 1)) (B.map (op σ) b₀) = E.map (op σ) (s d hd b₀) := by
      intro d hd σ hσ b₀ hb₀ hnP
      have hnPσ : ¬ P (q + 1) (B.map (op σ) b₀) := by
        intro hPσ
        obtain ⟨δ, _, hδσ⟩ := hσ.exists_section
        have hb0eq : b₀ = B.map (op δ) (B.map (op σ) b₀) := by rw [map_comp_op, hδσ, map_id_op]
        exact hnP (hb0eq ▸ hP δ _ hPσ)
      rw [hs_top (B.map (op σ) b₀)]
      split_ifs with hdq_case
      · obtain ⟨hdd, hσeq, hbeq⟩ := ezDecomp_unique hσ hb₀
          (hezS_degen (B.map (op σ) b₀)) (hezB_nd (B.map (op σ) b₀)) (hez_eq (B.map (op σ) b₀))
        have hd_eq : ezD (B.map (op σ) b₀) = d := hdd.symm
        have hdq : d ≤ q := hd_eq ▸ hdq_case
        rw [hs_le hdq hd]
        have hstep : ∀ {d' : Nat} (hd' : d = d') (hdq' : d' ≤ q)
            {σ' : Cube.mk (q + 1) ⟶ Cube.mk d'}
            {b' : B.obj (op (Cube.mk d'))}
            (hσ' : σ ≫ eqToHom (congrArg Cube.mk hd') = σ')
            (hb' : B.map (op (eqToHom (congrArg Cube.mk hd'.symm))) b₀ = b'),
            E.map (op σ') (sq d' hdq' b') = E.map (op σ) (sq d hdq b₀) := by
          rintro d' rfl _ σ' b' hσ' hb'
          rw [eqToHom_refl, Category.comp_id] at hσ'
          rw [eqToHom_refl, map_id_op] at hb'
          subst hσ' hb'; rfl
        exact hstep hdd hdq_case hσeq hbeq
      · obtain ⟨hdd, _, _⟩ := ezDecomp_unique hσ hb₀
          (hezS_degen (B.map (op σ) b₀)) (hezB_nd (B.map (op σ) b₀)) (hez_eq (B.map (op σ) b₀))
        have hndq : ¬ d ≤ q := by omega
        obtain rfl : d = q + 1 := by omega
        obtain rfl : σ = 𝟙 (Cube.mk (q + 1)) := hσ.eq_id_of_dim_eq
        rw [map_id_op, hs_top b₀]
        split_ifs with h2
        · exfalso; rw [map_id_op] at hdq_case; exact hdq_case h2
        · rw [map_id_op]
    have hs_nd_top : ∀ b₀ (hb₀ : IsNonDegen B b₀) (hnP : ¬ P (q + 1) b₀) i ε,
        E.map (op (Cube.face q i ε)) (s (q + 1) (le_refl (q + 1)) b₀) =
          sq q (le_refl q) (B.map (op (Cube.face q i ε)) b₀) := by
      intro b₀ hb₀ hnP i ε
      have h2 : s (q + 1) (le_refl (q + 1)) b₀ = liftND b₀ := by
        rw [hs_top b₀]
        split_ifs
        · have heq' : B.map (op (𝟙 (Cube.mk (q + 1)))) b₀ = B.map (op (ezS b₀)) (ezB b₀) := by
            rw [map_id_op]; exact hez_eq b₀
          obtain ⟨hdd, _, _⟩ := ezDecomp_unique (Cube.isDegen_id (Cube.mk (q + 1))) hb₀
            (hezS_degen b₀) (hezB_nd b₀) heq'
          omega
        · rfl
      rw [h2]; exact hlift_face b₀ i ε
    have hs_face : ∀ {d d' : Nat} (hd : d ≤ q + 1) (hd' : d' ≤ q + 1)
        (δ : Cube.mk d' ⟶ Cube.mk d) (hδ : Cube.IsFace δ)
        (b₀ : B.obj (op (Cube.mk d))) (hb₀ : IsNonDegen B b₀),
        E.map (op δ) (s d hd b₀) = s d' hd' (B.map (op δ) b₀) := by
      intro d d' hd hd' δ hδ b₀ hb₀
      by_cases hPd : P d b₀
      · have hPd' : P d' (B.map (op δ) b₀) := hP δ b₀ hPd
        rw [hs_rel hd b₀ hPd, hs_rel hd' (B.map (op δ) b₀) hPd', hs₀_nat δ b₀ hPd]
      · rcases d with _ | r
        · have hdz : d' = 0 := Nat.eq_zero_of_le_zero hδ.dim_le
          subst hdz
          obtain rfl : δ = 𝟙 (Cube.mk 0) := hδ.eq_id_of_dim_eq
          rw [map_id_op, map_id_op]
        · rcases Nat.eq_or_lt_of_le (hδ.dim_le : d' ≤ r + 1) with hd_eq | hdlt
          · obtain rfl : d' = r + 1 := hd_eq
            obtain rfl : δ = 𝟙 (Cube.mk (r + 1)) := hδ.eq_id_of_dim_eq
            rw [map_id_op, map_id_op]
          · rcases hδ.exists_comp_face_of_dim_lt (Nat.lt_succ_iff.mp hdlt) with
              ⟨δ', j, ε, hδ', hδeq⟩
            subst hδeq
            rw [← map_comp_op, ← map_comp_op]
            have hrq_le : r ≤ q := by omega
            have hd'_le : d' ≤ q := le_trans hδ'.dim_le hrq_le
            have hstep : E.map (op (Cube.face r j ε)) (s (r + 1) hd b₀) =
                sq r hrq_le (B.map (op (Cube.face r j ε)) b₀) := by
              rcases Nat.eq_or_lt_of_le hd with hrq | hrlt
              · have hrq' : r = q := by omega
                subst hrq'
                exact hs_nd_top b₀ hb₀ hPd j ε
              · rw [hs_le (by omega) hd]
                exact natq (r + 1) (by omega) r hrq_le (Cube.face r j ε) b₀
            rw [hstep, hs_le hd'_le hd']
            exact natq r hrq_le d' hd'_le δ' (B.map (op (Cube.face r j ε)) b₀)
    ⟨⟨s,
      (fun n hn b => by
        by_cases hPn : P n b
        · rw [hs_rel hn b hPn]; exact hs₀_sect n b hPn
        · by_cases hnq : n ≤ q
          · rw [hs_le hnq hn]; exact sectq n hnq b
          · obtain rfl : n = q + 1 := by omega
            rw [hs_top b]
            split_ifs with h2
            · have hnatp :=
                ConcreteCategory.congr_hom (p.naturality (op (ezS b))) (sq (ezD b) h2 (ezB b))
              change p.app (op (Cube.mk (q + 1))) (E.map (op (ezS b)) (sq (ezD b) h2 (ezB b))) =
                B.map (op (ezS b)) (p.app (op (Cube.mk (ezD b))) (sq (ezD b) h2 (ezB b))) at hnatp
              rw [hnatp, sectq (ezD b) h2 _, ← hez_eq b]
            · exact hlift_p b),
      (fun n hn n' hn' φ b => by
      by_cases hPn : P n b
      · have hPn' : P n' (B.map (op φ) b) := hP φ b hPn
        rw [hs_rel hn b hPn, hs_rel hn' (B.map (op φ) b) hPn', hs₀_nat φ b hPn]
      · rcases Nat.eq_or_lt_of_le hn with hnq | hnlt
        · obtain rfl : n = q + 1 := hnq
          obtain ⟨d, hd, σ, hσ, b₀, hb₀, rfl⟩ := exists_ezDecomp B (q + 1) b
          have hnPd : ¬ P d b₀ := fun hPd => hPn (hP σ b₀ hPd)
          rw [hs_degen hd σ hσ b₀ hb₀ hnPd, map_comp_op]
          obtain ⟨⟨⟨d_mid⟩, σ_ψ, δ_ψ⟩, ⟨hσ_ψ, hδ_ψ, hψ_fac⟩, -⟩ :=
            Cube.existsUnique_degen_comp_face (φ ≫ σ)
          dsimp only at hσ_ψ hδ_ψ hψ_fac
          rw [← hψ_fac, ← map_comp_op]
          have hdmid : d_mid ≤ q + 1 := le_trans hδ_ψ.dim_le hd
          rw [hs_face hd hdmid δ_ψ hδ_ψ b₀ hb₀]
          by_cases hPmid : P d_mid (B.map (op δ_ψ) b₀)
          · have hPn' : P n' (B.map (op φ) (B.map (op σ) b₀)) := by
              have h1 := hP σ_ψ _ hPmid
              rwa [map_comp_op, hψ_fac, ← map_comp_op] at h1
            rw [hs_rel hdmid _ hPmid, hs_rel hn' _ hPn', hs₀_nat σ_ψ _ hPmid,
              map_comp_op, hψ_fac, ← map_comp_op]
          · obtain ⟨d'', hd'', τ, hτ, b₁, hb₁, hbeq⟩ :=
              exists_ezDecomp B d_mid (B.map (op δ_ψ) b₀)
            have hnPd'' : ¬ P d'' b₁ := fun hPd'' => hPmid (hbeq ▸ hP τ b₁ hPd'')
            rw [hbeq]
            have hd''_le : d'' ≤ q + 1 := le_trans hd'' hdmid
            have hs_τ : s d_mid hdmid (B.map (op τ) b₁) = E.map (op τ) (s d'' hd''_le b₁) := by
              rcases Nat.eq_or_lt_of_le hdmid with rfl | hdmid_lt
              · exact hs_degen hd''_le τ hτ b₁ hb₁ hnPd''
              · have hdmid_q : d_mid ≤ q := Nat.lt_succ_iff.mp hdmid_lt
                have hd''q : d'' ≤ q := le_trans hd'' hdmid_q
                rw [hs_le hdmid_q hdmid, hs_le hd''q hd''_le]
                exact (natq d'' hd''q d_mid hdmid_q τ b₁).symm
            rw [hs_τ, map_comp_op]
            have hcomp_d : Cube.IsDegen (σ_ψ ≫ τ) := Cube.isDegen_comp hσ_ψ hτ
            have hback : B.map (op (σ_ψ ≫ τ)) b₁ = B.map (op φ) (B.map (op σ) b₀) := by
              rw [← map_comp_op, ← hbeq, map_comp_op, hψ_fac, ← map_comp_op]
            rcases Nat.eq_or_lt_of_le hn' with hn'eq | hn'lt
            · obtain rfl : n' = q + 1 := hn'eq
              rw [← hs_degen hd''_le (σ_ψ ≫ τ) hcomp_d b₁ hb₁ hnPd'', hback]
            · have hd''q : d'' ≤ q := Nat.lt_succ_iff.mp (lt_of_le_of_lt hcomp_d.dim_le hn'lt)
              rw [hs_le (by omega) hn', hs_le hd''q hd''_le,
                natq d'' hd''q n' (by omega) (σ_ψ ≫ τ) b₁, hback]
        · have hnq' : n ≤ q := Nat.lt_succ_iff.mp hnlt
          rcases Nat.eq_or_lt_of_le hn' with hn'eq | hn'lt
          · obtain rfl : n' = q + 1 := hn'eq
            obtain ⟨⟨⟨d⟩, σ_φ, δ_φ⟩, ⟨hσ_φ, hδ_φ, hφ_fac⟩, -⟩ :=
              Cube.existsUnique_degen_comp_face φ
            dsimp only at hσ_φ hδ_φ hφ_fac
            have hdq : d ≤ q := le_trans hδ_φ.dim_le hnq'
            rw [← hφ_fac, ← map_comp_op, ← map_comp_op,
              hs_le hnq' hn, natq n hnq' d hdq δ_φ b]
            by_cases hPmid : P d (B.map (op δ_φ) b)
            · have hPn' : P (q + 1) (B.map (op (σ_φ ≫ δ_φ)) b) := by
                have h1 := hP σ_φ _ hPmid
                rwa [map_comp_op] at h1
              rw [relq d hdq _ hPmid, hs₀_nat σ_φ _ hPmid, map_comp_op,
                hs_rel hn' _ hPn']
            · obtain ⟨d'', hd'', τ, hτ, b₁, hb₁, hbeq⟩ :=
                exists_ezDecomp B d (B.map (op δ_φ) b)
              have hnPd'' : ¬ P d'' b₁ := fun hPd'' => hPmid (hbeq ▸ hP τ b₁ hPd'')
              have hd''q : d'' ≤ q := le_trans hd'' hdq
              have hd''_le : d'' ≤ q + 1 := by omega
              have hcomp_d : Cube.IsDegen (σ_φ ≫ τ) := Cube.isDegen_comp hσ_φ hτ
              have hback : B.map (op (σ_φ ≫ τ)) b₁ = B.map (op σ_φ) (B.map (op δ_φ) b) := by
                rw [← map_comp_op, ← hbeq]
              rw [hbeq, ← natq d'' hd''q d hdq τ b₁, ← hs_le hd''q hd''_le b₁, map_comp_op,
                ← hs_degen hd''_le (σ_φ ≫ τ) hcomp_d b₁ hb₁ hnPd'', hback, hbeq]
          · have hn'q : n' ≤ q := Nat.lt_succ_iff.mp hn'lt
            rw [hs_le hnq' hn, hs_le hn'q hn']
            exact natq n hnq' n' hn'q φ b),
      fun n => hs_rel⟩,
      fun n hnq hn b => hs_le hnq hn b⟩
  let stage : ∀ m : Nat, StageType m := Nat.rec sZero (fun q st => (sSucc q st).1)
  have hcoh : ∀ {m₁ m₂ : Nat} (h₁₂ : m₁ ≤ m₂) (n : Nat) (hn₁ : n ≤ m₁) (hn₂ : n ≤ m₂) b,
      (stage m₁).1 n hn₁ b = (stage m₂).1 n hn₂ b := by
    intro m₁ m₂ h₁₂
    induction m₂ with
    | zero =>
      intro n hn₁ hn₂ b
      obtain rfl : m₁ = 0 := Nat.eq_zero_of_le_zero h₁₂
      rfl
    | succ q ihq =>
      intro n hn₁ hn₂ b
      rcases Nat.eq_or_lt_of_le h₁₂ with rfl | hlt
      · rfl
      · have hm₁q : m₁ ≤ q := Nat.lt_succ_iff.mp hlt
        have hnq : n ≤ q := le_trans hn₁ hm₁q
        exact (ihq hm₁q n hn₁ hnq b).trans (((sSucc q (stage q)).2 n hnq hn₂ b).symm)
  refine ⟨⟨fun m => TypeCat.ofHom fun b => (stage m.unop.dim).1 m.unop.dim (le_refl _) b, ?_⟩,
    ?_, ?_⟩
  · intro m₁ m₂ f
    ext b
    let M := max m₁.unop.dim m₂.unop.dim
    have h1 :=
      hcoh (le_max_left m₁.unop.dim m₂.unop.dim) m₁.unop.dim (le_refl _) (le_max_left _ _) b
    have h2 := hcoh (le_max_right m₁.unop.dim m₂.unop.dim) m₂.unop.dim (le_refl _)
      (le_max_right _ _) (B.map f b)
    have hn := (stage M).2.2.1 m₁.unop.dim (le_max_left _ _) m₂.unop.dim (le_max_right _ _)
      f.unop b
    change (stage m₂.unop.dim).1 m₂.unop.dim (le_refl _) (B.map f b) =
      E.map (op f.unop) ((stage m₁.unop.dim).1 m₁.unop.dim (le_refl _) b)
    exact h2.trans (hn.symm.trans (congrArg (E.map (op f.unop)) h1.symm))
  · ext m b
    exact (stage m.unop.dim).2.1 m.unop.dim (le_refl _) b
  · intro m b hPm
    exact (stage m).2.2.2 m (le_refl _) b hPm

private def baseVertex (m : Nat) : Cube.mk 0 ⟶ Cube.mk m where
  toFun _ := Sum.inr false
  mono {_ _ _ _} _ h₁ _ := absurd h₁ Sum.inr_ne_inl

/-- Every Reedy trivial fibration of cubical sets admits a natural section. -/
theorem exists_section_of_reedyLift {E B : CubeSet.{u}} (p : E ⟶ B)
    (h0 : ∀ b : B.obj (op (Cube.mk 0)), ∃ e : E.obj (op (Cube.mk 0)), p.app (op (Cube.mk 0)) e = b)
    (hsucc : ∀ (m : Nat) (b : B.obj (op (Cube.mk (m + 1)))) (f : Boundary m E),
      (∀ i ε, p.app (op (Cube.mk m)) (f.face i ε) = B.map (op (Cube.face m i ε)) b) →
      ∃ e : E.obj (op (Cube.mk (m + 1))),
        p.app (op (Cube.mk (m + 1))) e = b ∧ ∀ i ε, E.map (op (Cube.face m i ε)) e = f.face i ε) :
    ∃ s : B ⟶ E, s ≫ p = 𝟙 B := by
  obtain ⟨s, hs, _⟩ := exists_section_of_reedyLift_rel p (fun _ _ => False)
    (fun _ _ h => h) (fun m b => E.map (op (Cube.proj m)) (h0 (B.map (op (baseVertex m)) b)).choose)
    (fun _ _ h => False.elim h) (fun _ _ h => False.elim h) h0 hsucc
  exact ⟨s, hs⟩

end CubeSet

end CategoryTheory
