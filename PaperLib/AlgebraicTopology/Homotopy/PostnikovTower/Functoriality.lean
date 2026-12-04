/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovTower.Basic

/-!
# Functoriality and Graded-Bijectivity Detection of Postnikov and Whitehead Towers

This module develops the functorial and equivalence-functorial actions of graded additive
homomorphisms and additive equivalences on conditional group truncations (`CondTriv`), Postnikov
$n$-truncations (`PostnikovTrunc`), and Whitehead $n$-connective covers (`WhiteheadCover`), proves
three-way tower detection of graded bijectivity (`isGradedBijective_tfae`), and characterizes
$(n - 1)$-connectedness and $n$-truncation via graded bijectivity of the canonical Whitehead
inclusions and Postnikov projections:
1. Functorial action `PaperLib.AlgebraicTopology.CondTriv.map` and equivalence action
   `PaperLib.AlgebraicTopology.CondTriv.mapEquiv` on conditional truncations $G_{\mid P}$,
   naturality with respect to `CondTriv.proj`, `CondTriv.incl`, and `CondTriv.step`, and
   active/inactive bijectivity laws.
2. Stagewise tower pushforwards `PaperLib.AlgebraicTopology.postnikovMap`,
   `PaperLib.AlgebraicTopology.whiteheadMap`, `PaperLib.AlgebraicTopology.postnikovMapEquiv`, and
   `PaperLib.AlgebraicTopology.whiteheadMapEquiv`, naturality with tower projections, sections,
   inclusions, retractions, and transitions, and canonical `IsGradedHurewiczHom` intertwining
   squares (`PaperLib.AlgebraicTopology.isGradedHurewiczHom_postnikovProj`,
   `PaperLib.AlgebraicTopology.isGradedHurewiczHom_whiteheadIncl`).
3. Three-way equivalence (`List.TFAE`) between `IsGradedBijective` of a graded homomorphism $f$,
   `IsGradedBijective` of `postnikovMap` at all stages $n \in \mathbb{N}$, and `IsGradedBijective`
   of `whiteheadMap` at all stages $n \in \mathbb{N}$
   (`PaperLib.AlgebraicTopology.isGradedBijective_tfae`), together with the connectivity
   characterization
   `PaperLib.AlgebraicTopology.isGradedBijective_whiteheadIncl_iff_isGradedConnected` and
   truncation characterization
   `PaperLib.AlgebraicTopology.isGradedBijective_postnikovProj_iff`.
4. Concrete nontrivial integer models and sharpness theorems for `postnikovMap`, `whiteheadMap`,
   `whiteheadIncl`, and `postnikovProj`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicTopology.CondTriv.map`, `PaperLib.AlgebraicTopology.CondTriv.mapEquiv`:
  functorial and equivalence-functorial conditional group truncation.
* `PaperLib.AlgebraicTopology.postnikovMap`, `PaperLib.AlgebraicTopology.postnikovMapEquiv`,
  `PaperLib.AlgebraicTopology.whiteheadMap`, `PaperLib.AlgebraicTopology.whiteheadMapEquiv`:
  functorial and equivalence-functorial actions on Postnikov $n$-truncations and Whitehead
  $n$-connective covers.

## Main results

* `PaperLib.AlgebraicTopology.isGradedHurewiczHom_postnikovProj`,
  `PaperLib.AlgebraicTopology.isGradedHurewiczHom_whiteheadIncl`: canonical intertwining squares of
  `postnikovProj` and `whiteheadIncl` with `postnikovMap` and `whiteheadMap`.
* `PaperLib.AlgebraicTopology.isGradedBijective_iff_forall_postnikovMap`,
  `PaperLib.AlgebraicTopology.isGradedBijective_iff_forall_whiteheadMap`,
  `PaperLib.AlgebraicTopology.isGradedBijective_tfae`: three-way Postnikov and Whitehead tower
  detection of graded bijectivity.
* `PaperLib.AlgebraicTopology.isGradedBijective_whiteheadIncl_iff_isGradedConnected`,
  `PaperLib.AlgebraicTopology.isGradedBijective_postnikovProj_iff`: characterizations of
  $(n - 1)$-connectedness and $n$-truncation via graded bijectivity of `whiteheadIncl` and
  `postnikovProj`.

## References

* [A. Hatcher, *Algebraic Topology*][hatcher02], Cambridge University Press, 2002, Section 4.3,
  ISBN 0-521-79540-0, Zbl 1044.55001.
* [G. W. Whitehead, *Elements of Homotopy Theory*][whitehead_1978_elements], Graduate Texts in
  Mathematics 61, Springer-Verlag, New York, 1978, DOI 10.1007/978-1-4612-6318-0,
  ISBN 0-387-90336-4, MR516508.
* [J. P. May and K. Ponto, *More Concise Algebraic Topology*][may_ponto_2011], University of
  Chicago Press, 2011, DOI 10.7208/chicago/9780226511795.001.0001.
* [P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*][goerss-jardine-2009], Birkhäuser,
  Basel, 2009, DOI 10.1007/978-3-0346-0189-4, ISBN 978-3-0346-0188-7, MR2840650.
* [J.-L. Loday, *Spaces with finitely many non-trivial homotopy groups*][loday_1982_spaces],
  J. Pure Appl. Algebra 24 (1982), no. 2, 179--202, DOI 10.1016/0022-4049(82)90014-7.

## Tags

Postnikov tower, Whitehead tower, graded bijectivity, functoriality
-/

public section

namespace PaperLib.AlgebraicTopology

section FunctorialityOfPostnikovAndWhiteheadTowers

/- Independent group universes `u, v, w` parameterize `CondTriv` carriers (`PUnit.{u + 1}`) and
graded additive commutative group families across composable morphisms. -/
universe u v w

/-- Functorial action of an additive group homomorphism $f : G \to H$ on the conditional
truncations $G_{\mid P} \to H_{\mid P}$ (`CondTriv`), defined by
$\mathrm{pr}_P \circ f \circ \mathrm{in}_P$ via `CondTriv.proj` and `CondTriv.incl`. -/
@[expose]
def CondTriv.map (P : Prop) [Decidable P] {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (f : G →+ H) :
    CondTriv P G →+ CondTriv P H :=
  (CondTriv.proj P H).comp (f.comp (CondTriv.incl P G))

/-- Definitional unfolding of `CondTriv.map`. -/
lemma CondTriv.map_def (P : Prop) [Decidable P] {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (f : G →+ H) :
    CondTriv.map P f = (CondTriv.proj P H).comp (f.comp (CondTriv.incl P G)) :=
  rfl

/-- Pointwise evaluation of `CondTriv.map`. -/
@[grind =]
lemma CondTriv.map_apply (P : Prop) [Decidable P] {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (x : CondTriv P G) :
    CondTriv.map P f x = CondTriv.proj P H (f (CondTriv.incl P G x)) :=
  rfl

/-- Naturality of `CondTriv.proj` with respect to `CondTriv.map`:
$f_{\mid P} \circ \mathrm{pr}_P = \mathrm{pr}_P \circ f$. -/
@[simp, grind =]
theorem CondTriv.map_comp_proj (P : Prop) [Decidable P] {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (f : G →+ H) :
    (CondTriv.map P f).comp (CondTriv.proj P G) = (CondTriv.proj P H).comp f := by
  by_cases h : P
  · ext x
    simp only [AddMonoidHom.comp_apply, CondTriv.map_apply, CondTriv.incl_proj_of_pos G h]
  · rw [CondTriv.proj_eq_zero_of_neg G h, CondTriv.proj_eq_zero_of_neg H h,
      AddMonoidHom.comp_zero, AddMonoidHom.zero_comp]

/-- Pointwise form of `CondTriv.map_comp_proj`. -/
@[grind =]
lemma CondTriv.map_proj_apply (P : Prop) [Decidable P] {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (x : G) :
    CondTriv.map P f (CondTriv.proj P G x) = CondTriv.proj P H (f x) :=
  DFunLike.congr_fun (CondTriv.map_comp_proj P f) x

/-- Naturality of `CondTriv.incl` with respect to `CondTriv.map`:
$\mathrm{in}_P \circ f_{\mid P} = f \circ \mathrm{in}_P$. -/
@[simp, grind =]
theorem CondTriv.incl_comp_map (P : Prop) [Decidable P] {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (f : G →+ H) :
    (CondTriv.incl P H).comp (CondTriv.map P f) = f.comp (CondTriv.incl P G) := by
  by_cases h : P
  · ext x
    simp only [AddMonoidHom.comp_apply, CondTriv.map_apply, CondTriv.incl_proj_of_pos H h]
  · rw [CondTriv.incl_eq_zero_of_neg G h, CondTriv.incl_eq_zero_of_neg H h,
      AddMonoidHom.zero_comp, AddMonoidHom.comp_zero]

/-- Pointwise form of `CondTriv.incl_comp_map`. -/
@[grind =]
lemma CondTriv.incl_map_apply (P : Prop) [Decidable P] {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (x : CondTriv P G) :
    CondTriv.incl P H (CondTriv.map P f x) = f (CondTriv.incl P G x) :=
  DFunLike.congr_fun (CondTriv.incl_comp_map P f) x

/-- Applying `CondTriv.map` to the identity homomorphism yields the identity homomorphism on
$G_{\mid P}$ (`CondTriv`). -/
@[simp, grind =]
theorem CondTriv.map_id (P : Prop) [Decidable P] (G : Type u) [AddCommGroup G] :
    CondTriv.map P (AddMonoidHom.id G) = AddMonoidHom.id (CondTriv P G) := by
  ext x
  apply CondTriv.incl_injective P G
  simp only [CondTriv.incl_map_apply, AddMonoidHom.id_apply]

/-- `CondTriv.map` preserves composition of additive group homomorphisms. -/
@[simp, grind =]
theorem CondTriv.map_comp (P : Prop) [Decidable P] {G : Type u} {H : Type v} {K : Type w}
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] (g : H →+ K) (f : G →+ H) :
    CondTriv.map P (g.comp f) = (CondTriv.map P g).comp (CondTriv.map P f) := by
  ext x
  apply CondTriv.incl_injective P K
  simp only [CondTriv.incl_map_apply, AddMonoidHom.comp_apply]

/-- Applying `CondTriv.map` to the zero homomorphism yields the zero homomorphism. -/
@[simp, grind =]
theorem CondTriv.map_zero (P : Prop) [Decidable P] (G : Type u) (H : Type v)
    [AddCommGroup G] [AddCommGroup H] :
    CondTriv.map P (0 : G →+ H) = 0 := by
  ext x
  rw [CondTriv.map_apply, AddMonoidHom.zero_apply, AddMonoidHom.map_zero,
    AddMonoidHom.zero_apply]

/-- When $\neg P$ holds, $f_{\mid P}$ (`CondTriv.map`) is the zero homomorphism. -/
theorem CondTriv.map_eq_zero_of_neg {P : Prop} [Decidable P] {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (h : ¬ P) :
    CondTriv.map P f = 0 :=
  AddMonoidHom.ext fun x ↦ CondTriv.eq_zero_of_neg h (CondTriv.map P f x)

/-- Naturality of the transition homomorphism `CondTriv.step` with respect to `CondTriv.map`. -/
@[simp, grind =]
theorem CondTriv.step_comp_map (P Q : Prop) [Decidable P] [Decidable Q]
    {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) :
    (CondTriv.step P Q H).comp (CondTriv.map P f) =
      (CondTriv.map Q f).comp (CondTriv.step P Q G) := by
  by_cases hP : P
  · by_cases hQ : Q
    · ext x
      obtain ⟨g, rfl⟩ := CondTriv.proj_surjective P G x
      simp only [AddMonoidHom.comp_apply, CondTriv.map_proj_apply,
        CondTriv.step_proj_apply _ (fun _ ↦ hP)]
    · rw [CondTriv.step_eq_zero_of_neg H hQ, CondTriv.step_eq_zero_of_neg G hQ,
        AddMonoidHom.zero_comp, AddMonoidHom.comp_zero]
  · rw [CondTriv.map_eq_zero_of_neg f hP, CondTriv.step_eq_zero_of_neg_left G hP,
      AddMonoidHom.comp_zero, AddMonoidHom.comp_zero]

/-- Pointwise form of `CondTriv.step_comp_map`. -/
@[grind =]
lemma CondTriv.step_map_apply (P Q : Prop) [Decidable P] [Decidable Q]
    {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (x : CondTriv P G) :
    CondTriv.step P Q H (CondTriv.map P f x) = CondTriv.map Q f (CondTriv.step P Q G x) :=
  DFunLike.congr_fun (CondTriv.step_comp_map P Q f) x

/-- When $P$ holds, `CondTriv.map` $P$ $f$ is bijective if and only if $f$ is bijective. -/
theorem CondTriv.map_bijective_of_pos {P : Prop} [Decidable P] {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (h : P) :
    Function.Bijective (CondTriv.map P f) ↔ Function.Bijective f := by
  rw [CondTriv.map_def, AddMonoidHom.coe_comp, AddMonoidHom.coe_comp,
    Function.Bijective.of_comp_iff' (CondTriv.proj_bijective H h),
    Function.Bijective.of_comp_iff f (CondTriv.incl_bijective G h)]

/-- When $\neg P$ holds, $f_{\mid P}$ (`CondTriv.map`) is bijective between subsingleton groups. -/
theorem CondTriv.map_bijective_of_neg {P : Prop} [Decidable P] {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (h : ¬ P) :
    Function.Bijective (CondTriv.map P f) :=
  ⟨fun x y _ ↦ (CondTriv.eq_zero_of_neg h x).trans (CondTriv.eq_zero_of_neg h y).symm,
   fun y ↦ ⟨0, (AddMonoidHom.map_zero (CondTriv.map P f)).trans (CondTriv.eq_zero_of_neg h y).symm⟩⟩

/-- For any bijective homomorphism $f : G \to H$, $f_{\mid P}$ (`CondTriv.map`) is bijective. -/
theorem CondTriv.map_bijective (P : Prop) [Decidable P] {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] {f : G →+ H} (hf : Function.Bijective f) :
    Function.Bijective (CondTriv.map P f) := by
  by_cases h : P
  · exact (CondTriv.map_bijective_of_pos f h).mpr hf
  · exact CondTriv.map_bijective_of_neg f h

/-- Functorial action of an additive group isomorphism $e : G \simeq H$ on conditional
truncations $G_{\mid P} \simeq H_{\mid P}$ (`CondTriv`). -/
@[expose]
def CondTriv.mapEquiv (P : Prop) [Decidable P] {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    CondTriv P G ≃+ CondTriv P H where
  toFun := CondTriv.map P e.toAddMonoidHom
  invFun := CondTriv.map P e.symm.toAddMonoidHom
  left_inv x := by
    apply CondTriv.incl_injective P G
    simp only [CondTriv.incl_map_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
  right_inv y := by
    apply CondTriv.incl_injective P H
    simp only [CondTriv.incl_map_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  map_add' := map_add (CondTriv.map P e.toAddMonoidHom)

/-- Underlying additive homomorphism of `CondTriv.mapEquiv`. -/
lemma CondTriv.toAddMonoidHom_mapEquiv (P : Prop) [Decidable P] {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    (CondTriv.mapEquiv P e).toAddMonoidHom = CondTriv.map P e.toAddMonoidHom :=
  rfl

/-- Forward evaluation of `CondTriv.mapEquiv` agrees with `CondTriv.map`. -/
@[simp, grind =]
lemma CondTriv.mapEquiv_apply (P : Prop) [Decidable P] {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (x : CondTriv P G) :
    CondTriv.mapEquiv P e x = CondTriv.map P e.toAddMonoidHom x :=
  rfl

/-- The inverse of `CondTriv.mapEquiv` for $e$ is `CondTriv.mapEquiv` for $e^{-1}$. -/
@[simp, grind =]
lemma CondTriv.mapEquiv_symm (P : Prop) [Decidable P] {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    (CondTriv.mapEquiv P e).symm = CondTriv.mapEquiv P e.symm :=
  rfl

/-- Inverse evaluation of `CondTriv.mapEquiv` agrees with `CondTriv.map` along $e^{-1}$. -/
@[grind =]
lemma CondTriv.mapEquiv_symm_apply (P : Prop) [Decidable P] {G : Type u} {H : Type v}
    [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (y : CondTriv P H) :
    (CondTriv.mapEquiv P e).symm y = CondTriv.map P e.symm.toAddMonoidHom y :=
  rfl

/-- Applying `CondTriv.mapEquiv` to the identity additive equivalence yields the identity additive
equivalence on $G_{\mid P}$ (`CondTriv`). -/
@[simp, grind =]
theorem CondTriv.mapEquiv_refl (P : Prop) [Decidable P] (G : Type u) [AddCommGroup G] :
    CondTriv.mapEquiv P (AddEquiv.refl G) = AddEquiv.refl (CondTriv P G) :=
  AddEquiv.ext fun x ↦ DFunLike.congr_fun (CondTriv.map_id P G) x

/-- `CondTriv.mapEquiv` preserves composition of additive group isomorphisms. -/
@[simp, grind =]
theorem CondTriv.mapEquiv_trans (P : Prop) [Decidable P] {G : Type u} {H : Type v} {K : Type w}
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] (e₁ : G ≃+ H) (e₂ : H ≃+ K) :
    CondTriv.mapEquiv P (e₁.trans e₂) =
      (CondTriv.mapEquiv P e₁).trans (CondTriv.mapEquiv P e₂) :=
  AddEquiv.ext fun x ↦
    DFunLike.congr_fun (CondTriv.map_comp P e₂.toAddMonoidHom e₁.toAddMonoidHom) x

variable {πX : ℕ → Type u} {πY : ℕ → Type v} {πZ : ℕ → Type w}
variable [∀ k : ℕ, AddCommGroup (πX k)] [∀ k : ℕ, AddCommGroup (πY k)]
  [∀ k : ℕ, AddCommGroup (πZ k)]

private lemma postnikovProj_eq_zero_of_gt {π : ℕ → Type u} [∀ k, AddCommGroup (π k)]
    {n k : ℕ} (hk : n < k) (x : π k) :
    postnikovProj π n k x = 0 := by
  rw [postnikovProj_def, CondTriv.proj_eq_zero_of_neg (π k) (Nat.not_le.mpr hk),
    AddMonoidHom.zero_apply]

private lemma whiteheadIncl_eq_zero_of_lt {π : ℕ → Type u} [∀ k, AddCommGroup (π k)]
    {n k : ℕ} (hk : k < n) (x : WhiteheadCover π n k) :
    whiteheadIncl π n k x = 0 := by
  rw [whiteheadIncl_def, CondTriv.incl_eq_zero_of_neg (π k) (Nat.not_le.mpr hk),
    AddMonoidHom.zero_apply]

/-- The induced homomorphism $P_n(\pi^X)_k \to P_n(\pi^Y)_k$ on Postnikov $n$-truncations
(`PostnikovTrunc`) associated to a graded homomorphism $f : \pi^X \to \pi^Y$. -/
@[expose]
def postnikovMap (f : ∀ k : ℕ, πX k →+ πY k) (n k : ℕ) :
    PostnikovTrunc πX n k →+ PostnikovTrunc πY n k :=
  CondTriv.map (k ≤ n) (f k)

/-- Definitional unfolding of `postnikovMap` in terms of `CondTriv.map`. -/
lemma postnikovMap_def (f : ∀ k : ℕ, πX k →+ πY k) (n k : ℕ) :
    postnikovMap f n k = CondTriv.map (k ≤ n) (f k) :=
  rfl

/-- The induced homomorphism $W_n(\pi^X)_k \to W_n(\pi^Y)_k$ on Whitehead $n$-connective covers
(`WhiteheadCover`) associated to a graded homomorphism $f : \pi^X \to \pi^Y$. -/
@[expose]
def whiteheadMap (f : ∀ k : ℕ, πX k →+ πY k) (n k : ℕ) :
    WhiteheadCover πX n k →+ WhiteheadCover πY n k :=
  CondTriv.map (n ≤ k) (f k)

/-- Definitional unfolding of `whiteheadMap` in terms of `CondTriv.map`. -/
lemma whiteheadMap_def (f : ∀ k : ℕ, πX k →+ πY k) (n k : ℕ) :
    whiteheadMap f n k = CondTriv.map (n ≤ k) (f k) :=
  rfl

/-- Pointwise evaluation of `postnikovMap`. -/
@[grind =]
lemma postnikovMap_apply (f : ∀ k : ℕ, πX k →+ πY k) (n k : ℕ) (x : PostnikovTrunc πX n k) :
    postnikovMap f n k x = postnikovProj πY n k (f k (postnikovSection πX n k x)) := by
  rw [postnikovMap_def, CondTriv.map_apply, postnikovProj_def, postnikovSection_def]

/-- Pointwise evaluation of `whiteheadMap`. -/
@[grind =]
lemma whiteheadMap_apply (f : ∀ k : ℕ, πX k →+ πY k) (n k : ℕ) (x : WhiteheadCover πX n k) :
    whiteheadMap f n k x = whiteheadRetr πY n k (f k (whiteheadIncl πX n k x)) := by
  rw [whiteheadMap_def, CondTriv.map_apply, whiteheadRetr_def, whiteheadIncl_def]

/-- Naturality of `postnikovProj` with respect to `postnikovMap`. -/
@[simp, grind =]
theorem postnikovMap_comp_postnikovProj (f : ∀ k : ℕ, πX k →+ πY k) (n k : ℕ) :
    (postnikovMap f n k).comp (postnikovProj πX n k) = (postnikovProj πY n k).comp (f k) := by
  rw [postnikovMap_def, postnikovProj_def, postnikovProj_def, CondTriv.map_comp_proj]

/-- Pointwise form of `postnikovMap_comp_postnikovProj`. -/
@[grind =]
lemma postnikovMap_postnikovProj_apply (f : ∀ k : ℕ, πX k →+ πY k) (n k : ℕ) (x : πX k) :
    postnikovMap f n k (postnikovProj πX n k x) = postnikovProj πY n k (f k x) :=
  DFunLike.congr_fun (postnikovMap_comp_postnikovProj f n k) x

/-- Naturality of `postnikovSection` with respect to `postnikovMap`. -/
@[simp, grind =]
theorem postnikovSection_comp_postnikovMap (f : ∀ k : ℕ, πX k →+ πY k) (n k : ℕ) :
    (postnikovSection πY n k).comp (postnikovMap f n k) = (f k).comp (postnikovSection πX n k) := by
  rw [postnikovMap_def, postnikovSection_def, postnikovSection_def, CondTriv.incl_comp_map]

/-- Pointwise form of `postnikovSection_comp_postnikovMap`. -/
@[grind =]
lemma postnikovSection_postnikovMap_apply (f : ∀ k : ℕ, πX k →+ πY k) (n k : ℕ)
    (x : PostnikovTrunc πX n k) :
    postnikovSection πY n k (postnikovMap f n k x) = f k (postnikovSection πX n k x) :=
  DFunLike.congr_fun (postnikovSection_comp_postnikovMap f n k) x

/-- Naturality of `postnikovTransition` with respect to `postnikovMap`. -/
@[simp, grind =]
theorem postnikovTransition_comp_postnikovMap (f : ∀ k : ℕ, πX k →+ πY k) (m n k : ℕ) :
    (postnikovTransition πY m n k).comp (postnikovMap f m k) =
      (postnikovMap f n k).comp (postnikovTransition πX m n k) := by
  rw [postnikovMap_def, postnikovMap_def, postnikovTransition_def, postnikovTransition_def,
    CondTriv.step_comp_map]

/-- Pointwise form of `postnikovTransition_comp_postnikovMap`. -/
@[grind =]
lemma postnikovTransition_postnikovMap_apply (f : ∀ k : ℕ, πX k →+ πY k) (m n k : ℕ)
    (x : PostnikovTrunc πX m k) :
    postnikovTransition πY m n k (postnikovMap f m k x) =
      postnikovMap f n k (postnikovTransition πX m n k x) :=
  DFunLike.congr_fun (postnikovTransition_comp_postnikovMap f m n k) x

/-- Naturality of `whiteheadIncl` with respect to `whiteheadMap`. -/
@[simp, grind =]
theorem whiteheadIncl_comp_whiteheadMap (f : ∀ k : ℕ, πX k →+ πY k) (n k : ℕ) :
    (whiteheadIncl πY n k).comp (whiteheadMap f n k) = (f k).comp (whiteheadIncl πX n k) := by
  rw [whiteheadMap_def, whiteheadIncl_def, whiteheadIncl_def, CondTriv.incl_comp_map]

/-- Pointwise form of `whiteheadIncl_comp_whiteheadMap`. -/
@[grind =]
lemma whiteheadIncl_whiteheadMap_apply (f : ∀ k : ℕ, πX k →+ πY k) (n k : ℕ)
    (x : WhiteheadCover πX n k) :
    whiteheadIncl πY n k (whiteheadMap f n k x) = f k (whiteheadIncl πX n k x) :=
  DFunLike.congr_fun (whiteheadIncl_comp_whiteheadMap f n k) x

/-- Naturality of `whiteheadRetr` with respect to `whiteheadMap`. -/
@[simp, grind =]
theorem whiteheadMap_comp_whiteheadRetr (f : ∀ k : ℕ, πX k →+ πY k) (n k : ℕ) :
    (whiteheadMap f n k).comp (whiteheadRetr πX n k) = (whiteheadRetr πY n k).comp (f k) := by
  rw [whiteheadMap_def, whiteheadRetr_def, whiteheadRetr_def, CondTriv.map_comp_proj]

/-- Pointwise form of `whiteheadMap_comp_whiteheadRetr`. -/
@[grind =]
lemma whiteheadMap_whiteheadRetr_apply (f : ∀ k : ℕ, πX k →+ πY k) (n k : ℕ) (x : πX k) :
    whiteheadMap f n k (whiteheadRetr πX n k x) = whiteheadRetr πY n k (f k x) :=
  DFunLike.congr_fun (whiteheadMap_comp_whiteheadRetr f n k) x

/-- Naturality of `whiteheadTransition` with respect to `whiteheadMap`. -/
@[simp, grind =]
theorem whiteheadTransition_comp_whiteheadMap (f : ∀ k : ℕ, πX k →+ πY k) (m n k : ℕ) :
    (whiteheadTransition πY m n k).comp (whiteheadMap f m k) =
      (whiteheadMap f n k).comp (whiteheadTransition πX m n k) := by
  rw [whiteheadMap_def, whiteheadMap_def, whiteheadTransition_def, whiteheadTransition_def,
    CondTriv.step_comp_map]

/-- Pointwise form of `whiteheadTransition_comp_whiteheadMap`. -/
@[grind =]
lemma whiteheadTransition_whiteheadMap_apply (f : ∀ k : ℕ, πX k →+ πY k) (m n k : ℕ)
    (x : WhiteheadCover πX m k) :
    whiteheadTransition πY m n k (whiteheadMap f m k x) =
      whiteheadMap f n k (whiteheadTransition πX m n k x) :=
  DFunLike.congr_fun (whiteheadTransition_comp_whiteheadMap f m n k) x

/-- Every graded homomorphism $f : \pi^X \to \pi^Y$ and stage $n \in \mathbb{N}$ induces an
intertwining pair $(f, P_n(f))$ (`IsGradedHurewiczHom`) between the Postnikov projections
`postnikovProj`. -/
theorem isGradedHurewiczHom_postnikovProj (f : ∀ k : ℕ, πX k →+ πY k) (n : ℕ) :
    IsGradedHurewiczHom (postnikovProj πX n) (postnikovProj πY n) f (postnikovMap f n) :=
  (isGradedHurewiczHom_iff _ _ _ _).mpr (postnikovMap_comp_postnikovProj f n)

/-- Every graded homomorphism $f : \pi^X \to \pi^Y$ and stage $n \in \mathbb{N}$ induces an
intertwining pair $(W_n(f), f)$ (`IsGradedHurewiczHom`) between the Whitehead inclusions
`whiteheadIncl`. -/
theorem isGradedHurewiczHom_whiteheadIncl (f : ∀ k : ℕ, πX k →+ πY k) (n : ℕ) :
    IsGradedHurewiczHom (whiteheadIncl πX n) (whiteheadIncl πY n) (whiteheadMap f n) f :=
  (isGradedHurewiczHom_iff _ _ _ _).mpr fun k ↦ (whiteheadIncl_comp_whiteheadMap f n k).symm

variable (πX) in
/-- Applying `postnikovMap` to the degreewise identity homomorphism yields the identity on
$P_n(\pi^X)_k$ (`PostnikovTrunc`). -/
@[simp, grind =]
theorem postnikovMap_id (n k : ℕ) :
    postnikovMap (fun j : ℕ ↦ AddMonoidHom.id (πX j)) n k =
      AddMonoidHom.id (PostnikovTrunc πX n k) :=
  CondTriv.map_id (k ≤ n) (πX k)

/-- `postnikovMap` preserves degreewise composition of additive group homomorphisms. -/
@[simp]
theorem postnikovMap_comp (g : ∀ k : ℕ, πY k →+ πZ k) (f : ∀ k : ℕ, πX k →+ πY k) (n k : ℕ) :
    postnikovMap (fun j : ℕ ↦ (g j).comp (f j)) n k =
      (postnikovMap g n k).comp (postnikovMap f n k) :=
  CondTriv.map_comp (k ≤ n) (g k) (f k)

variable (πX πY) in
/-- Applying `postnikovMap` to the zero graded homomorphism yields the zero homomorphism. -/
@[simp, grind =]
theorem postnikovMap_zero (n k : ℕ) :
    postnikovMap (fun j : ℕ ↦ (0 : πX j →+ πY j)) n k = 0 :=
  CondTriv.map_zero (k ≤ n) (πX k) (πY k)

variable (πX) in
/-- Applying `whiteheadMap` to the degreewise identity homomorphism yields the identity on
$W_n(\pi^X)_k$ (`WhiteheadCover`). -/
@[simp, grind =]
theorem whiteheadMap_id (n k : ℕ) :
    whiteheadMap (fun j : ℕ ↦ AddMonoidHom.id (πX j)) n k =
      AddMonoidHom.id (WhiteheadCover πX n k) :=
  CondTriv.map_id (n ≤ k) (πX k)

/-- `whiteheadMap` preserves degreewise composition of additive group homomorphisms. -/
@[simp]
theorem whiteheadMap_comp (g : ∀ k : ℕ, πY k →+ πZ k) (f : ∀ k : ℕ, πX k →+ πY k) (n k : ℕ) :
    whiteheadMap (fun j : ℕ ↦ (g j).comp (f j)) n k =
      (whiteheadMap g n k).comp (whiteheadMap f n k) :=
  CondTriv.map_comp (n ≤ k) (g k) (f k)

variable (πX πY) in
/-- Applying `whiteheadMap` to the zero graded homomorphism yields the zero homomorphism. -/
@[simp, grind =]
theorem whiteheadMap_zero (n k : ℕ) :
    whiteheadMap (fun j : ℕ ↦ (0 : πX j →+ πY j)) n k = 0 :=
  CondTriv.map_zero (n ≤ k) (πX k) (πY k)

/-- In degrees $k > n$, $P_n(f)_k$ (`postnikovMap`) is the zero homomorphism. -/
theorem postnikovMap_eq_zero_of_gt (f : ∀ k : ℕ, πX k →+ πY k) {n k : ℕ} (hk : n < k) :
    postnikovMap f n k = 0 :=
  CondTriv.map_eq_zero_of_neg (f k) (Nat.not_le.mpr hk)

/-- In degrees $k \le n$, $P_n(f)_k$ (`postnikovMap`) is bijective if and only if $f_k$ is
bijective. -/
theorem postnikovMap_bijective_of_le (f : ∀ k : ℕ, πX k →+ πY k) {n k : ℕ} (hk : k ≤ n) :
    Function.Bijective (postnikovMap f n k) ↔ Function.Bijective (f k) :=
  CondTriv.map_bijective_of_pos (f k) hk

/-- In degrees $k > n$, $P_n(f)_k$ (`postnikovMap`) is bijective between subsingleton groups. -/
theorem postnikovMap_bijective_of_gt (f : ∀ k : ℕ, πX k →+ πY k) {n k : ℕ} (hk : n < k) :
    Function.Bijective (postnikovMap f n k) :=
  CondTriv.map_bijective_of_neg (f k) (Nat.not_le.mpr hk)

/-- In degrees $k < n$, $W_n(f)_k$ (`whiteheadMap`) is the zero homomorphism. -/
theorem whiteheadMap_eq_zero_of_lt (f : ∀ k : ℕ, πX k →+ πY k) {n k : ℕ} (hk : k < n) :
    whiteheadMap f n k = 0 :=
  CondTriv.map_eq_zero_of_neg (f k) (Nat.not_le.mpr hk)

/-- In degrees $k \ge n$, $W_n(f)_k$ (`whiteheadMap`) is bijective if and only if $f_k$ is
bijective. -/
theorem whiteheadMap_bijective_of_ge (f : ∀ k : ℕ, πX k →+ πY k) {n k : ℕ} (hk : n ≤ k) :
    Function.Bijective (whiteheadMap f n k) ↔ Function.Bijective (f k) :=
  CondTriv.map_bijective_of_pos (f k) hk

/-- In degrees $k < n$, $W_n(f)_k$ (`whiteheadMap`) is bijective between subsingleton groups. -/
theorem whiteheadMap_bijective_of_lt (f : ∀ k : ℕ, πX k →+ πY k) {n k : ℕ} (hk : k < n) :
    Function.Bijective (whiteheadMap f n k) :=
  CondTriv.map_bijective_of_neg (f k) (Nat.not_le.mpr hk)

/-- The induced additive group isomorphism $P_n(\pi^X)_k \simeq P_n(\pi^Y)_k$ on Postnikov
$n$-truncations (`PostnikovTrunc`) associated to a degreewise isomorphism
$e : \pi^X \simeq \pi^Y$. -/
@[expose]
def postnikovMapEquiv (e : ∀ k : ℕ, πX k ≃+ πY k) (n k : ℕ) :
    PostnikovTrunc πX n k ≃+ PostnikovTrunc πY n k :=
  CondTriv.mapEquiv (k ≤ n) (e k)

/-- Definitional unfolding of `postnikovMapEquiv` in terms of `CondTriv.mapEquiv`. -/
lemma postnikovMapEquiv_def (e : ∀ k : ℕ, πX k ≃+ πY k) (n k : ℕ) :
    postnikovMapEquiv e n k = CondTriv.mapEquiv (k ≤ n) (e k) :=
  rfl

/-- Forward evaluation of `postnikovMapEquiv` agrees with `postnikovMap`. -/
@[simp, grind =]
lemma postnikovMapEquiv_apply (e : ∀ k : ℕ, πX k ≃+ πY k) (n k : ℕ)
    (x : PostnikovTrunc πX n k) :
    postnikovMapEquiv e n k x = postnikovMap (fun j ↦ (e j).toAddMonoidHom) n k x :=
  rfl

/-- The inverse of `postnikovMapEquiv` for $e$ is `postnikovMapEquiv` for $e^{-1}$. -/
@[simp, grind =]
lemma postnikovMapEquiv_symm (e : ∀ k : ℕ, πX k ≃+ πY k) (n k : ℕ) :
    (postnikovMapEquiv e n k).symm = postnikovMapEquiv (fun j ↦ (e j).symm) n k :=
  rfl

/-- Inverse evaluation of `postnikovMapEquiv` agrees with `postnikovMap` along $e^{-1}$. -/
@[grind =]
lemma postnikovMapEquiv_symm_apply (e : ∀ k : ℕ, πX k ≃+ πY k) (n k : ℕ)
    (y : PostnikovTrunc πY n k) :
    (postnikovMapEquiv e n k).symm y = postnikovMap (fun j ↦ (e j).symm.toAddMonoidHom) n k y :=
  rfl

variable (πX) in
/-- Applying `postnikovMapEquiv` to the family of identity additive equivalences yields the
identity additive equivalence on $P_n(\pi^X)_k$ (`PostnikovTrunc`). -/
@[simp, grind =]
theorem postnikovMapEquiv_refl (n k : ℕ) :
    postnikovMapEquiv (fun j : ℕ ↦ AddEquiv.refl (πX j)) n k =
      AddEquiv.refl (PostnikovTrunc πX n k) :=
  CondTriv.mapEquiv_refl (k ≤ n) (πX k)

/-- `postnikovMapEquiv` preserves degreewise composition of additive group isomorphisms. -/
@[simp]
theorem postnikovMapEquiv_trans (e₁ : ∀ k : ℕ, πX k ≃+ πY k) (e₂ : ∀ k : ℕ, πY k ≃+ πZ k)
    (n k : ℕ) :
    postnikovMapEquiv (fun j : ℕ ↦ (e₁ j).trans (e₂ j)) n k =
      (postnikovMapEquiv e₁ n k).trans (postnikovMapEquiv e₂ n k) :=
  CondTriv.mapEquiv_trans (k ≤ n) (e₁ k) (e₂ k)

/-- The induced additive group isomorphism $W_n(\pi^X)_k \simeq W_n(\pi^Y)_k$ on Whitehead
$n$-connective covers (`WhiteheadCover`) associated to a degreewise isomorphism
$e : \pi^X \simeq \pi^Y$. -/
@[expose]
def whiteheadMapEquiv (e : ∀ k : ℕ, πX k ≃+ πY k) (n k : ℕ) :
    WhiteheadCover πX n k ≃+ WhiteheadCover πY n k :=
  CondTriv.mapEquiv (n ≤ k) (e k)

/-- Definitional unfolding of `whiteheadMapEquiv` in terms of `CondTriv.mapEquiv`. -/
lemma whiteheadMapEquiv_def (e : ∀ k : ℕ, πX k ≃+ πY k) (n k : ℕ) :
    whiteheadMapEquiv e n k = CondTriv.mapEquiv (n ≤ k) (e k) :=
  rfl

/-- Forward evaluation of `whiteheadMapEquiv` agrees with `whiteheadMap`. -/
@[simp, grind =]
lemma whiteheadMapEquiv_apply (e : ∀ k : ℕ, πX k ≃+ πY k) (n k : ℕ)
    (x : WhiteheadCover πX n k) :
    whiteheadMapEquiv e n k x = whiteheadMap (fun j ↦ (e j).toAddMonoidHom) n k x :=
  rfl

/-- The inverse of `whiteheadMapEquiv` for $e$ is `whiteheadMapEquiv` for $e^{-1}$. -/
@[simp, grind =]
lemma whiteheadMapEquiv_symm (e : ∀ k : ℕ, πX k ≃+ πY k) (n k : ℕ) :
    (whiteheadMapEquiv e n k).symm = whiteheadMapEquiv (fun j ↦ (e j).symm) n k :=
  rfl

/-- Inverse evaluation of `whiteheadMapEquiv` agrees with `whiteheadMap` along $e^{-1}$. -/
@[grind =]
lemma whiteheadMapEquiv_symm_apply (e : ∀ k : ℕ, πX k ≃+ πY k) (n k : ℕ)
    (y : WhiteheadCover πY n k) :
    (whiteheadMapEquiv e n k).symm y = whiteheadMap (fun j ↦ (e j).symm.toAddMonoidHom) n k y :=
  rfl

variable (πX) in
/-- Applying `whiteheadMapEquiv` to the family of identity additive equivalences yields the
identity additive equivalence on $W_n(\pi^X)_k$ (`WhiteheadCover`). -/
@[simp, grind =]
theorem whiteheadMapEquiv_refl (n k : ℕ) :
    whiteheadMapEquiv (fun j : ℕ ↦ AddEquiv.refl (πX j)) n k =
      AddEquiv.refl (WhiteheadCover πX n k) :=
  CondTriv.mapEquiv_refl (n ≤ k) (πX k)

/-- `whiteheadMapEquiv` preserves degreewise composition of additive group isomorphisms. -/
@[simp]
theorem whiteheadMapEquiv_trans (e₁ : ∀ k : ℕ, πX k ≃+ πY k) (e₂ : ∀ k : ℕ, πY k ≃+ πZ k)
    (n k : ℕ) :
    whiteheadMapEquiv (fun j : ℕ ↦ (e₁ j).trans (e₂ j)) n k =
      (whiteheadMapEquiv e₁ n k).trans (whiteheadMapEquiv e₂ n k) :=
  CondTriv.mapEquiv_trans (n ≤ k) (e₁ k) (e₂ k)

/-- Any graded bijective family $f$ induces a graded bijective family $P_n(f)$ (`postnikovMap`)
on Postnikov $n$-truncations for every stage $n \in \mathbb{N}$. -/
theorem IsGradedBijective.postnikovMap {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (n : ℕ) :
    IsGradedBijective (postnikovMap f n) :=
  (isGradedBijective_iff _).mpr fun k ↦
    CondTriv.map_bijective (k ≤ n) ((isGradedBijective_iff f).mp hf k)

/-- Any graded bijective family $f$ induces a graded bijective family $W_n(f)$ (`whiteheadMap`)
on Whitehead $n$-connective covers for every stage $n \in \mathbb{N}$. -/
theorem IsGradedBijective.whiteheadMap {f : ∀ k : ℕ, πX k →+ πY k}
    (hf : IsGradedBijective f) (n : ℕ) :
    IsGradedBijective (whiteheadMap f n) :=
  (isGradedBijective_iff _).mpr fun k ↦
    CondTriv.map_bijective (n ≤ k) ((isGradedBijective_iff f).mp hf k)

/-- Postnikov tower detection of graded bijectivity: a graded morphism $f$ is graded bijective
if and only if the induced map $P_n(f)$ (`postnikovMap`) on Postnikov $n$-truncations is
graded bijective for every stage $n \in \mathbb{N}$. -/
theorem isGradedBijective_iff_forall_postnikovMap (f : ∀ k : ℕ, πX k →+ πY k) :
    IsGradedBijective f ↔ ∀ n : ℕ, IsGradedBijective (postnikovMap f n) :=
  ⟨fun hf n ↦ IsGradedBijective.postnikovMap hf n,
   fun h ↦ (isGradedBijective_iff f).mpr fun k ↦
     (postnikovMap_bijective_of_le f (Nat.le_refl k)).mp
       ((isGradedBijective_iff _).mp (h k) k)⟩

/-- Whitehead tower detection of graded bijectivity: a graded morphism $f$ is graded bijective
if and only if the induced map $W_n(f)$ (`whiteheadMap`) on Whitehead $n$-connective covers is
graded bijective for every stage $n \in \mathbb{N}$. -/
theorem isGradedBijective_iff_forall_whiteheadMap (f : ∀ k : ℕ, πX k →+ πY k) :
    IsGradedBijective f ↔ ∀ n : ℕ, IsGradedBijective (whiteheadMap f n) :=
  ⟨fun hf n ↦ IsGradedBijective.whiteheadMap hf n,
   fun h ↦ (isGradedBijective_iff f).mpr fun k ↦
     (whiteheadMap_bijective_of_ge f (Nat.le_refl k)).mp
       ((isGradedBijective_iff _).mp (h k) k)⟩

/-- For any graded family of additive group homomorphisms $f : \pi^X \to \pi^Y$, the following
three conditions are equivalent:
1. $f$ is graded bijective (`IsGradedBijective`);
2. $P_n(f)$ (`postnikovMap`) is graded bijective for every $n \in \mathbb{N}$;
3. $W_n(f)$ (`whiteheadMap`) is graded bijective for every $n \in \mathbb{N}$. -/
theorem isGradedBijective_tfae (f : ∀ k : ℕ, πX k →+ πY k) :
    [IsGradedBijective f,
     ∀ n : ℕ, IsGradedBijective (postnikovMap f n),
     ∀ n : ℕ, IsGradedBijective (whiteheadMap f n)].TFAE := by
  intro a ha b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  grind [isGradedBijective_iff_forall_postnikovMap f,
    isGradedBijective_iff_forall_whiteheadMap f]

/-- For any graded family of additive commutative groups $\pi$ and $n \in \mathbb{N}$, the
Whitehead cover inclusion $j^{(n)} : W_n(\pi) \to \pi$ (`whiteheadIncl`) is graded bijective
if and only if $\pi_k$ vanishes in all degrees $k < n$. -/
theorem isGradedBijective_whiteheadIncl_iff (π : ℕ → Type u) [∀ k : ℕ, AddCommGroup (π k)]
    (n : ℕ) : IsGradedBijective (whiteheadIncl π n) ↔ ∀ k < n, ∀ x : π k, x = 0 := by
  refine ⟨fun h k hk x ↦ ?_, fun h ↦ (isGradedBijective_iff _).mpr fun k ↦ ?_⟩
  · obtain ⟨w, hw⟩ := (h.surjective k) x
    rw [← hw, whiteheadIncl_eq_zero_of_lt hk]
  · by_cases hk : n ≤ k
    · rw [whiteheadIncl_def]
      exact CondTriv.incl_bijective (π k) hk
    · rw [whiteheadIncl_def]
      refine ⟨CondTriv.incl_injective (n ≤ k) (π k), fun x ↦ ⟨0, ?_⟩⟩
      rw [map_zero, h k (Nat.lt_of_not_ge hk) x]

/-- For any graded family of additive commutative groups $\pi$ and $n \in \mathbb{N}$, the
Whitehead cover inclusion $j^{(n)} : W_n(\pi) \to \pi$ (`whiteheadIncl`) is graded bijective
if and only if $\pi$ is $(n - 1)$-connected (`IsGradedConnected`). -/
theorem isGradedBijective_whiteheadIncl_iff_isGradedConnected
    (π : ℕ → Type u) [∀ k : ℕ, AddCommGroup (π k)] (n : ℕ) :
    IsGradedBijective (whiteheadIncl π n) ↔ IsGradedConnected π n :=
  (isGradedBijective_whiteheadIncl_iff π n).trans (isGradedConnected_iff π n).symm

/-- For any graded family of additive commutative groups $\pi$ and $n \in \mathbb{N}$, the
Postnikov truncation projection $p^{(n)} : \pi \to P_n(\pi)$ (`postnikovProj`) is graded
bijective if and only if $\pi_k$ vanishes in all degrees $k > n$. -/
theorem isGradedBijective_postnikovProj_iff (π : ℕ → Type u) [∀ k : ℕ, AddCommGroup (π k)]
    (n : ℕ) : IsGradedBijective (postnikovProj π n) ↔ ∀ k > n, ∀ x : π k, x = 0 := by
  refine ⟨fun h k hk x ↦ ?_, fun h ↦ (isGradedBijective_iff _).mpr fun k ↦ ?_⟩
  · apply h.injective k
    rw [map_zero, postnikovProj_eq_zero_of_gt hk]
  · by_cases hk : k ≤ n
    · rw [postnikovProj_def]
      exact CondTriv.proj_bijective (π k) hk
    · rw [postnikovProj_def]
      refine ⟨fun x y _ ↦ ?_, CondTriv.proj_surjective (k ≤ n) (π k)⟩
      rw [h k (Nat.lt_of_not_ge hk) x, h k (Nat.lt_of_not_ge hk) y]

end FunctorialityOfPostnikovAndWhiteheadTowers

section TowerFunctorialityWitnesses

/-- In threshold degree $n$, the Postnikov pushforward `postnikovMap` of `negIntGradedHom` is
distinct from `AddMonoidHom.id` on $P_n(\mathbb{Z})_n$. -/
theorem postnikovMap_negIntGradedHom_ne_id (n : ℕ) :
    postnikovMap negIntGradedHom n n ≠ AddMonoidHom.id (PostnikovTrunc (fun _ : ℕ ↦ ℤ) n n) := by
  intro h
  have h1 := DFunLike.congr_fun h (postnikovProj (fun _ : ℕ ↦ ℤ) n n 1)
  rw [postnikovMap_postnikovProj_apply, negIntGradedHom_apply, AddMonoidHom.id_apply] at h1
  have h2 := congrArg (postnikovSection (fun _ : ℕ ↦ ℤ) n n) h1
  rw [postnikovSection_postnikovProj_self, postnikovSection_postnikovProj_self] at h2
  omega

/-- In threshold degree $n$, the Whitehead pushforward `whiteheadMap` of `negIntGradedHom` is
distinct from `AddMonoidHom.id` on $W_n(\mathbb{Z})_n$. -/
theorem whiteheadMap_negIntGradedHom_ne_id (n : ℕ) :
    whiteheadMap negIntGradedHom n n ≠ AddMonoidHom.id (WhiteheadCover (fun _ : ℕ ↦ ℤ) n n) := by
  intro h
  have h1 := DFunLike.congr_fun h (whiteheadRetr (fun _ : ℕ ↦ ℤ) n n 1)
  rw [whiteheadMap_whiteheadRetr_apply, negIntGradedHom_apply, AddMonoidHom.id_apply] at h1
  have h2 := congrArg (whiteheadIncl (fun _ : ℕ ↦ ℤ) n n) h1
  rw [whiteheadIncl_whiteheadRetr_self, whiteheadIncl_whiteheadRetr_self] at h2
  omega

/-- For any graded family of additive commutative groups $\pi$ and stage $n \in \mathbb{N}$, the
Whitehead inclusion $W_n(W_n(\pi)) \to W_n(\pi)$ (`whiteheadIncl`) is graded bijective. -/
theorem isGradedBijective_whiteheadIncl_whiteheadCover {π : ℕ → Type*}
    [∀ k : ℕ, AddCommGroup (π k)] (n : ℕ) :
    IsGradedBijective (whiteheadIncl (WhiteheadCover π n) n) :=
  (isGradedBijective_whiteheadIncl_iff_isGradedConnected (WhiteheadCover π n) n).mpr
    (isGradedConnected_whiteheadCover π n)

/-- Non-tautology of Whitehead-inclusion graded bijectivity: on the constant integer family
$k \mapsto \mathbb{Z}$, `whiteheadIncl` at stage $n + 1$ is not graded bijective. -/
theorem not_isGradedBijective_whiteheadIncl_int_succ (n : ℕ) :
    ¬ IsGradedBijective (whiteheadIncl (fun _ : ℕ ↦ ℤ) (n + 1)) := by
  rw [isGradedBijective_whiteheadIncl_iff_isGradedConnected]
  exact not_isGradedConnected_const_int_succ n

/-- For any graded family of additive commutative groups $\pi$ and stage $n \in \mathbb{N}$, the
Postnikov projection $P_n(\pi) \to P_n(P_n(\pi))$ (`postnikovProj`) is graded bijective. -/
theorem isGradedBijective_postnikovProj_postnikovTrunc {π : ℕ → Type*}
    [∀ k : ℕ, AddCommGroup (π k)] (n : ℕ) :
    IsGradedBijective (postnikovProj (PostnikovTrunc π n) n) := by
  rw [isGradedBijective_postnikovProj_iff]
  exact fun _ hk x ↦ CondTriv.eq_zero_of_neg (Nat.not_le.mpr hk) x

/-- Non-tautology of Postnikov-projection graded bijectivity: on the constant integer family
$k \mapsto \mathbb{Z}$, `postnikovProj` at stage $n$ is not graded bijective. -/
theorem not_isGradedBijective_postnikovProj_int (n : ℕ) :
    ¬ IsGradedBijective (postnikovProj (fun _ : ℕ ↦ ℤ) n) := by
  rw [isGradedBijective_postnikovProj_iff]
  intro h
  exact Int.one_ne_zero (h (n + 1) (Nat.lt_succ_self n) 1)

end TowerFunctorialityWitnesses

end PaperLib.AlgebraicTopology
