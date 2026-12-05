module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Path 2-Homotopies, Tracks, and Convex Cube Parameter Interpolation

For a topological space `X` and continuous paths `p, q : Path x y`, retaining relative path
homotopies `F : Path.Homotopy p q` up to boundary-preserving `2`-homotopy relative to the square
boundary `unitInterval.squareBoundary` (`∂(I × I)`) produces *tracks* `Path.Track p q`.

All vertical groupoid laws, horizontal interchange laws, and reparametrization naturalities follow
uniformly from a single convex parameter-interpolation engine
(`Path.Homotopy.twoHomotopic_of_convex_interpolation` and
`Path.Homotopy.twoHomotopic_of_factor_convex`) on convex subsets of real topological vector spaces.

## Main declarations

* `unitInterval.squareBoundary`: the topological boundary `∂(I × I)` of the unit square.
* `Path.Homotopy.TwoHomotopy`, `Path.Homotopy.TwoHomotopic`, `Path.Homotopy.twoHomotopicSetoid`:
  boundary-preserving `2`-homotopies between relative path homotopies and their setoid.
* `Path.Track`: tracks modulo `TwoHomotopic`, with vertical (`Path.Track.id`, `Path.Track.vcomp`,
  `Path.Track.symm`), horizontal (`Path.Track.hcomp`, `Path.Track.whiskerLeft`,
  `Path.Track.whiskerRight`), and functorial (`Path.Track.map`) operations.
* `Path.Homotopy.assocParam`, `Path.Homotopy.transReflParam`, `Path.Homotopy.reflTransParam`,
  `Path.Homotopy.affineInterp`: canonical unit-interval reparametrization maps for associativity,
  right/left unitor pause-collapsing, and affine parameter interpolation.
* `Path.Homotopy.ofParameterMap`, `Path.Homotopy.TwoHomotopy.ofConvexInterpolation`,
  `Path.Homotopy.twoHomotopic_of_convex_interpolation`,
  `Path.Homotopy.twoHomotopic_of_factor_convex`, `Path.Homotopy.twoHomotopic_of_factor_path`,
  `Path.Homotopy.twoHomotopic_of_factor_homotopy`, `Path.Homotopy.twoHomotopic_reparam_naturality`:
  convex cube parameter interpolation and its `1`D, `2`D, and naturality specializations.
* `Path.Track.id_vcomp`, `Path.Track.vcomp_id`, `Path.Track.vcomp_assoc`, `Path.Track.vcomp_symm`,
  `Path.Track.symm_vcomp`, `Path.Track.vcomp_hcomp_vcomp`,
  `Path.Track.whiskerLeft_vcomp_whiskerRight`, `Path.Track.whiskerRight_vcomp_whiskerLeft`:
  vertical groupoid and horizontal interchange laws on tracks.
-/

@[expose] public section

noncomputable section

open Set
open scoped unitInterval Topology

universe u v w

/-! ### Unit-Square Boundary -/

namespace unitInterval

/-- The topological boundary `∂(I × I)` of the unit square `I × I`. -/
def squareBoundary : Set (I × I) :=
  {p : I × I | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1}

/-- Membership characterization of `unitInterval.squareBoundary`. -/
@[simp, grind =]
theorem mem_squareBoundary_iff {p : I × I} :
    p ∈ squareBoundary ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 := Iff.rfl

/-- Every point `(0, t)` on the bottom edge lies in `unitInterval.squareBoundary`. -/
theorem fst_zero_mem_squareBoundary (t : I) : ((0 : I), t) ∈ squareBoundary := .inl rfl

/-- Every point `(1, t)` on the top edge lies in `unitInterval.squareBoundary`. -/
theorem fst_one_mem_squareBoundary (t : I) : ((1 : I), t) ∈ squareBoundary :=
  .inr (.inl rfl)

/-- Every point `(s, 0)` on the left edge lies in `unitInterval.squareBoundary`. -/
theorem snd_zero_mem_squareBoundary (s : I) : (s, (0 : I)) ∈ squareBoundary :=
  .inr (.inr (.inl rfl))

/-- Every point `(s, 1)` on the right edge lies in `unitInterval.squareBoundary`. -/
theorem snd_one_mem_squareBoundary (s : I) : (s, (1 : I)) ∈ squareBoundary :=
  .inr (.inr (.inr rfl))

end unitInterval

/-- Clamped first-half rescaling `s ↦ projIcc 0 1 (2s)` on `I`. -/
def unitIntervalDoubleLeft (s : I) : I := Set.projIcc 0 1 zero_le_one (2 * (s : ℝ))

/-- Continuity of `unitIntervalDoubleLeft`. -/
@[fun_prop]
theorem continuous_unitIntervalDoubleLeft : Continuous unitIntervalDoubleLeft :=
  continuous_projIcc.comp (by fun_prop)

/-- Explicit formula for `unitIntervalDoubleLeft s` when `s ≤ 1 / 2`. -/
theorem unitIntervalDoubleLeft_of_le {s : I} (h : (s : ℝ) ≤ 1 / 2) :
    unitIntervalDoubleLeft s = ⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, h⟩⟩ :=
  Set.projIcc_of_mem zero_le_one ⟨by linarith [s.2.1], by linarith⟩

/-- Value of `unitIntervalDoubleLeft` at `0`. -/
@[simp] theorem unitIntervalDoubleLeft_zero : unitIntervalDoubleLeft 0 = 0 :=
  Subtype.ext (by simp [unitIntervalDoubleLeft])

/-- Value of `unitIntervalDoubleLeft` at `s = 1 / 2`. -/
theorem unitIntervalDoubleLeft_of_eq_half {s : I} (h : (s : ℝ) = 1 / 2) :
    unitIntervalDoubleLeft s = 1 :=
  Subtype.ext (by simp [unitIntervalDoubleLeft, h])

/-- Clamped second-half rescaling `s ↦ projIcc 0 1 (2s - 1)` on `I`. -/
def unitIntervalDoubleRight (s : I) : I := Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1)

/-- Continuity of `unitIntervalDoubleRight`. -/
@[fun_prop]
theorem continuous_unitIntervalDoubleRight : Continuous unitIntervalDoubleRight :=
  continuous_projIcc.comp (by fun_prop)

/-- Explicit formula for `unitIntervalDoubleRight s` when `s > 1 / 2`. -/
theorem unitIntervalDoubleRight_of_gt {s : I} (h : ¬ (s : ℝ) ≤ 1 / 2) :
    unitIntervalDoubleRight s =
      ⟨2 * s - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, s.2.2⟩⟩ :=
  Set.projIcc_of_mem zero_le_one ⟨by linarith [not_le.1 h], by linarith [s.2.2]⟩

/-- Value of `unitIntervalDoubleRight` at `1`. -/
@[simp] theorem unitIntervalDoubleRight_one : unitIntervalDoubleRight 1 = 1 :=
  Subtype.ext (by norm_num [unitIntervalDoubleRight])

/-- Value of `unitIntervalDoubleRight` at `s = 1 / 2`. -/
theorem unitIntervalDoubleRight_of_eq_half {s : I} (h : (s : ℝ) = 1 / 2) :
    unitIntervalDoubleRight s = 0 :=
  Subtype.ext (by norm_num [unitIntervalDoubleRight, h])

/-! ### Path 2-Homotopies and Tracks -/

namespace Path

section Homotopy

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {x y z : X}

namespace Homotopy

/-- Any two relative path homotopies between the same paths agree on `squareBoundary`. -/
theorem apply_eq_of_mem_squareBoundary {p q : Path x y} (F G : Path.Homotopy p q) {w : I × I}
    (hw : w ∈ unitInterval.squareBoundary) : F w = G w := by
  rcases w with ⟨s, t⟩
  rcases hw with h | h | h | h <;> dsimp at h ⊢ <;> subst h <;> simp

/-- A boundary-preserving *path `2`-homotopy* between `F G : Path.Homotopy p q`. -/
abbrev TwoHomotopy {p q : Path x y} (F G : Path.Homotopy p q) :=
  ContinuousMap.HomotopyRel F.toContinuousMap G.toContinuousMap unitInterval.squareBoundary

namespace TwoHomotopy

/-- Constant path `2`-homotopy on `F`. -/
def refl {p q : Path x y} (F : Path.Homotopy p q) : TwoHomotopy F F :=
  ContinuousMap.HomotopyRel.refl F.toContinuousMap unitInterval.squareBoundary

/-- Time-reversal of a path `2`-homotopy. -/
def symm {p q : Path x y} {F G : Path.Homotopy p q} (W : TwoHomotopy F G) : TwoHomotopy G F :=
  ContinuousMap.HomotopyRel.symm W

/-- Concatenation of path `2`-homotopies. -/
def trans {p q : Path x y} {F G H : Path.Homotopy p q} (W₁ : TwoHomotopy F G)
    (W₂ : TwoHomotopy G H) : TwoHomotopy F H :=
  ContinuousMap.HomotopyRel.trans W₁ W₂

/-- Pointwise casting of a path `2`-homotopy to homotopies with equal underlying maps on `I × I`. -/
def cast {p q p' q' : Path x y} {F G : Path.Homotopy p q} {F' G' : Path.Homotopy p' q'}
    (W : TwoHomotopy F G) (hF : ∀ w, F w = F' w) (hG : ∀ w, G w = G' w) : TwoHomotopy F' G' :=
  ContinuousMap.HomotopyRel.cast W (ContinuousMap.ext hF) (ContinuousMap.ext hG)

/-- Pushforward of a path `2`-homotopy along `φ : C(X, Y)`. -/
def map {p q : Path x y} {F G : Path.Homotopy p q} (W : TwoHomotopy F G) (φ : C(X, Y)) :
    TwoHomotopy (F.map φ) (G.map φ) :=
  (W.compContinuousMap φ).cast (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl)

/-- Vertical reversal `s ↦ σ s` of a path `2`-homotopy. -/
def symmMap {p q : Path x y} {F G : Path.Homotopy p q} (W : TwoHomotopy F G) :
    TwoHomotopy F.symm G.symm where
  toFun ust := W (ust.1, (σ ust.2.1, ust.2.2))
  continuous_toFun := W.continuous.comp (by fun_prop)
  map_zero_left st := W.apply_zero (σ st.1, st.2)
  map_one_left st := W.apply_one (σ st.1, st.2)
  prop' u st hst := W.eq_fst u <| by
    rcases hst with h | h | h | h
    · exact .inr (.inl (by simp [h]))
    · exact .inl (by simp [h])
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

/-- Vertical concatenation of path `2`-homotopies. -/
def vcomp {p q r : Path x y} {F F' : Path.Homotopy p q} {G G' : Path.Homotopy q r}
    (W₁ : TwoHomotopy F F') (W₂ : TwoHomotopy G G') :
    TwoHomotopy (F.trans G) (F'.trans G') where
  toFun ust :=
    if (ust.2.1 : ℝ) ≤ 1 / 2 then W₁ (ust.1, (unitIntervalDoubleLeft ust.2.1, ust.2.2))
    else W₂ (ust.1, (unitIntervalDoubleRight ust.2.1, ust.2.2))
  continuous_toFun :=
    continuous_if_le (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
      continuous_const (W₁.continuous.comp (by fun_prop)).continuousOn
      (W₂.continuous.comp (by fun_prop)).continuousOn fun ust hust ↦ by
        rw [unitIntervalDoubleLeft_of_eq_half hust, unitIntervalDoubleRight_of_eq_half hust,
          W₁.eq_fst _ (unitInterval.fst_one_mem_squareBoundary _),
          W₂.eq_fst _ (unitInterval.fst_zero_mem_squareBoundary _)]
        simp
  map_zero_left st := by
    change _ = (F.trans G) st; rw [Homotopy.trans_apply]; split_ifs with h
    · rw [unitIntervalDoubleLeft_of_le h]; exact W₁.apply_zero _
    · rw [unitIntervalDoubleRight_of_gt h]; exact W₂.apply_zero _
  map_one_left st := by
    change _ = (F'.trans G') st; rw [Homotopy.trans_apply]; split_ifs with h
    · rw [unitIntervalDoubleLeft_of_le h]; exact W₁.apply_one _
    · rw [unitIntervalDoubleRight_of_gt h]; exact W₂.apply_one _
  prop' u st hst := by
    change (if (st.1 : ℝ) ≤ 1 / 2 then _ else _) = (F.trans G) st
    rw [Homotopy.trans_apply]; split_ifs with h
    · rw [unitIntervalDoubleLeft_of_le h]; refine W₁.eq_fst u ?_
      rcases hst with hs | hs | ht | ht
      · exact .inl (Subtype.ext (by simp [hs]))
      · exfalso; rw [hs] at h; norm_num at h
      · exact .inr (.inr (.inl ht))
      · exact .inr (.inr (.inr ht))
    · rw [unitIntervalDoubleRight_of_gt h]; refine W₂.eq_fst u ?_
      rcases hst with hs | hs | ht | ht
      · exfalso; rw [hs] at h; norm_num at h
      · exact .inr (.inl (Subtype.ext (by norm_num [hs])))
      · exact .inr (.inr (.inl ht))
      · exact .inr (.inr (.inr ht))

/-- Horizontal concatenation of path `2`-homotopies. -/
def hcomp {f f' : Path x y} {g g' : Path y z}
    {F F' : Path.Homotopy f f'} {G G' : Path.Homotopy g g'}
    (W₁ : TwoHomotopy F F') (W₂ : TwoHomotopy G G') :
    TwoHomotopy (F.hcomp G) (F'.hcomp G') where
  toFun ust :=
    if (ust.2.2 : ℝ) ≤ 1 / 2 then W₁ (ust.1, (ust.2.1, unitIntervalDoubleLeft ust.2.2))
    else W₂ (ust.1, (ust.2.1, unitIntervalDoubleRight ust.2.2))
  continuous_toFun :=
    continuous_if_le (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
      continuous_const (W₁.continuous.comp (by fun_prop)).continuousOn
      (W₂.continuous.comp (by fun_prop)).continuousOn fun ust hust ↦ by
        rw [unitIntervalDoubleLeft_of_eq_half hust, unitIntervalDoubleRight_of_eq_half hust,
          W₁.eq_fst _ (unitInterval.snd_one_mem_squareBoundary _),
          W₂.eq_fst _ (unitInterval.snd_zero_mem_squareBoundary _)]
        simp
  map_zero_left st := by
    change _ = (F.hcomp G) st; rw [Homotopy.hcomp_apply]; split_ifs with h
    · rw [unitIntervalDoubleLeft_of_le h]; exact W₁.apply_zero _
    · rw [unitIntervalDoubleRight_of_gt h]; exact W₂.apply_zero _
  map_one_left st := by
    change _ = (F'.hcomp G') st; rw [Homotopy.hcomp_apply]; split_ifs with h
    · rw [unitIntervalDoubleLeft_of_le h]; exact W₁.apply_one _
    · rw [unitIntervalDoubleRight_of_gt h]; exact W₂.apply_one _
  prop' u st hst := by
    change (if (st.2 : ℝ) ≤ 1 / 2 then _ else _) = (F.hcomp G) st
    rw [Homotopy.hcomp_apply]; split_ifs with h
    · rw [unitIntervalDoubleLeft_of_le h]; refine W₁.eq_fst u ?_
      rcases hst with hs | hs | ht | ht
      · exact .inl hs
      · exact .inr (.inl hs)
      · exact .inr (.inr (.inl (Subtype.ext (by simp [ht]))))
      · exfalso; rw [ht] at h; norm_num at h
    · rw [unitIntervalDoubleRight_of_gt h]; refine W₂.eq_fst u ?_
      rcases hst with hs | hs | ht | ht
      · exact .inl hs
      · exact .inr (.inl hs)
      · exfalso; rw [ht] at h; norm_num at h
      · exact .inr (.inr (.inr (Subtype.ext (by norm_num [ht]))))

end TwoHomotopy

/-- Existence of a boundary-preserving path `2`-homotopy between `F` and `G`. -/
def TwoHomotopic {p q : Path x y} (F G : Path.Homotopy p q) : Prop :=
  Nonempty (TwoHomotopy F G)

/-- `TwoHomotopic F G` holds if and only if `TwoHomotopy F G` is nonempty. -/
@[simp, grind =]
theorem twoHomotopic_iff {p q : Path x y} {F G : Path.Homotopy p q} :
    TwoHomotopic F G ↔ Nonempty (TwoHomotopy F G) := Iff.rfl

namespace TwoHomotopic

/-- Reflexivity of `TwoHomotopic`. -/
@[refl] theorem refl {p q : Path x y} (F : Path.Homotopy p q) : TwoHomotopic F F :=
  ⟨TwoHomotopy.refl F⟩

/-- Symmetry of `TwoHomotopic`. -/
@[symm] theorem symm {p q : Path x y} {F G : Path.Homotopy p q} (h : TwoHomotopic F G) :
    TwoHomotopic G F := Nonempty.map TwoHomotopy.symm h

/-- Transitivity of `TwoHomotopic`. -/
@[trans] theorem trans {p q : Path x y} {F G H : Path.Homotopy p q} (h₁ : TwoHomotopic F G)
    (h₂ : TwoHomotopic G H) : TwoHomotopic F H := Nonempty.map2 TwoHomotopy.trans h₁ h₂

/-- `TwoHomotopic` is an equivalence relation on `Path.Homotopy p q`. -/
theorem equivalence (p q : Path x y) : Equivalence (@TwoHomotopic X _ x y p q) :=
  ⟨refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Pointwise casting of `TwoHomotopic` to homotopies with equal underlying maps on `I × I`. -/
theorem cast {p q p' q' : Path x y} {F G : Path.Homotopy p q} {F' G' : Path.Homotopy p' q'}
    (h : TwoHomotopic F G) (hF : ∀ w, F w = F' w) (hG : ∀ w, G w = G' w) : TwoHomotopic F' G' :=
  Nonempty.map (fun W ↦ W.cast hF hG) h

/-- Pushforward of `TwoHomotopic` along a continuous map `φ : C(X, Y)`. -/
theorem map {p q : Path x y} {F G : Path.Homotopy p q} (h : TwoHomotopic F G) (φ : C(X, Y)) :
    TwoHomotopic (F.map φ) (G.map φ) := Nonempty.map (fun W ↦ W.map φ) h

/-- Vertical reversal preserves `TwoHomotopic`. -/
theorem symmMap {p q : Path x y} {F G : Path.Homotopy p q} (h : TwoHomotopic F G) :
    TwoHomotopic F.symm G.symm := Nonempty.map TwoHomotopy.symmMap h

/-- Vertical concatenation preserves `TwoHomotopic`. -/
theorem vcomp {p q r : Path x y} {F F' : Path.Homotopy p q} {G G' : Path.Homotopy q r}
    (h₁ : TwoHomotopic F F') (h₂ : TwoHomotopic G G') : TwoHomotopic (F.trans G) (F'.trans G') :=
  Nonempty.map2 TwoHomotopy.vcomp h₁ h₂

/-- Horizontal concatenation preserves `TwoHomotopic`. -/
theorem hcomp {f f' : Path x y} {g g' : Path y z}
    {F F' : Path.Homotopy f f'} {G G' : Path.Homotopy g g'}
    (h₁ : TwoHomotopic F F') (h₂ : TwoHomotopic G G') : TwoHomotopic (F.hcomp G) (F'.hcomp G') :=
  Nonempty.map2 TwoHomotopy.hcomp h₁ h₂

end TwoHomotopic

/-- The setoid on `Path.Homotopy p q` given by `TwoHomotopic`. -/
@[instance_reducible]
def twoHomotopicSetoid (p q : Path x y) : Setoid (Path.Homotopy p q) :=
  ⟨TwoHomotopic, TwoHomotopic.equivalence p q⟩

end Homotopy

/-! ### Tracks and Vertical/Horizontal Track Algebra -/

/-- A *track* between continuous paths `p q : Path x y` is an equivalence class of relative path
homotopies modulo `TwoHomotopic`. -/
def Track (p q : Path x y) : Type u :=
  Quotient (Homotopy.twoHomotopicSetoid p q)

namespace Track

/-- Quotient projection sending `F : Path.Homotopy p q` to its track. -/
def mk {p q : Path x y} (F : Path.Homotopy p q) : Track p q :=
  Quotient.mk (Homotopy.twoHomotopicSetoid p q) F

/-- Surjectivity of the quotient projection `Track.mk`. -/
theorem mk_surjective {p q : Path x y} : Function.Surjective (@Track.mk X _ x y p q) :=
  Quotient.mk_surjective

/-- Two homotopies represent the same track if and only if they are `2`-homotopic. -/
@[simp, grind =]
theorem mk_eq_mk_iff {p q : Path x y} {F G : Path.Homotopy p q} :
    Track.mk F = Track.mk G ↔ F.TwoHomotopic G :=
  Quotient.eq (r := Homotopy.twoHomotopicSetoid p q)

/-- Induction principle for tracks. -/
@[induction_eliminator]
protected theorem ind {p q : Path x y} {motive : Track p q → Prop}
    (mk : ∀ F : Path.Homotopy p q, motive (Track.mk F)) (η : Track p q) : motive η :=
  Quotient.ind mk η

/-- Two-variable induction principle for tracks. -/
@[elab_as_elim]
protected theorem ind₂ {x' y' : Y} {p q : Path x y} {p' q' : Path x' y'}
    {motive : Track p q → Track p' q' → Prop}
    (mk : ∀ (F : Path.Homotopy p q) (G : Path.Homotopy p' q'), motive (Track.mk F) (Track.mk G))
    (η : Track p q) (θ : Track p' q') : motive η θ := by
  induction η with | mk F => induction θ with | mk G => exact mk F G

/-- Three-variable induction principle for tracks. -/
@[elab_as_elim]
protected theorem ind₃ {p₁ q₁ p₂ q₂ p₃ q₃ : Path x y}
    {motive : Track p₁ q₁ → Track p₂ q₂ → Track p₃ q₃ → Prop}
    (mk : ∀ F₁ F₂ F₃, motive (Track.mk F₁) (Track.mk F₂) (Track.mk F₃))
    (η₁ : Track p₁ q₁) (η₂ : Track p₂ q₂) (η₃ : Track p₃ q₃) : motive η₁ η₂ η₃ := by
  induction η₁ with | mk F₁ => induction η₂ with | mk F₂ => induction η₃ with | mk F₃ =>
  exact mk F₁ F₂ F₃

/-- A track between `p` and `q` exists if and only if `p` and `q` are homotopic. -/
@[simp, grind =]
theorem nonempty_iff_homotopic {p q : Path x y} : Nonempty (Track p q) ↔ p.Homotopic q :=
  ⟨fun ⟨η⟩ ↦ by induction η with | mk F => exact ⟨F⟩, fun ⟨F⟩ ↦ ⟨Track.mk F⟩⟩

/-- The identity track on `p : Path x y`. -/
def id (p : Path x y) : Track p p := Track.mk (Homotopy.refl p)

/-- The track of the reflexive path homotopy `Homotopy.refl p` is `Track.id p`. -/
@[simp, grind =]
theorem mk_refl (p : Path x y) : Track.mk (Homotopy.refl p) = Track.id p := rfl

/-- Vertical composition of tracks. -/
def vcomp {p q r : Path x y} (η : Track p q) (θ : Track q r) : Track p r :=
  Quotient.map₂ Homotopy.trans (fun _ _ h₁ _ _ h₂ ↦ Homotopy.TwoHomotopic.vcomp h₁ h₂) η θ

/-- Vertical composition of tracks on representatives is homotopy concatenation. -/
@[simp, grind =]
theorem mk_vcomp {p q r : Path x y} (F : Path.Homotopy p q) (G : Path.Homotopy q r) :
    (Track.mk F).vcomp (Track.mk G) = Track.mk (F.trans G) := rfl

/-- Vertical inverse (time-reversal) of a track. -/
def symm {p q : Path x y} (η : Track p q) : Track q p :=
  Quotient.map Homotopy.symm (fun _ _ h ↦ Homotopy.TwoHomotopic.symmMap h) η

/-- Time-reversal of a track on a representative is `Homotopy.symm`. -/
@[simp, grind =]
theorem mk_symm {p q : Path x y} (F : Path.Homotopy p q) : (Track.mk F).symm = Track.mk F.symm :=
  rfl

/-- Time-reversal of tracks is an involution. -/
@[simp, grind =]
theorem symm_symm {p q : Path x y} (η : Track p q) : η.symm.symm = η := by
  induction η with | mk F => simp

/-- Time-reversal of the identity track `Track.id p` is `Track.id p`. -/
@[simp, grind =]
theorem symm_id (p : Path x y) : (Track.id p).symm = Track.id p :=
  congrArg Track.mk (DFunLike.ext _ _ fun _ ↦ rfl)

/-- Horizontal composition of tracks `η : Track f f'` and `θ : Track g g'`. -/
def hcomp {f f' : Path x y} {g g' : Path y z} (η : Track f f') (θ : Track g g') :
    Track (f.trans g) (f'.trans g') :=
  Quotient.map₂ Homotopy.hcomp (fun _ _ h₁ _ _ h₂ ↦ Homotopy.TwoHomotopic.hcomp h₁ h₂) η θ

/-- Horizontal composition of tracks on representatives is `Homotopy.hcomp`. -/
@[simp, grind =]
theorem mk_hcomp {f f' : Path x y} {g g' : Path y z} (F : Path.Homotopy f f')
    (G : Path.Homotopy g g') : (Track.mk F).hcomp (Track.mk G) = Track.mk (F.hcomp G) := rfl

/-- Left whiskering of `θ : Track g g'` by `f : Path x y`. -/
def whiskerLeft (f : Path x y) {g g' : Path y z} (θ : Track g g') :
    Track (f.trans g) (f.trans g') := (Track.id f).hcomp θ

/-- Definitional unfolding of `Track.whiskerLeft` as horizontal composition with `Track.id f`. -/
theorem whiskerLeft_def (f : Path x y) {g g' : Path y z} (θ : Track g g') :
    Track.whiskerLeft f θ = (Track.id f).hcomp θ := rfl

/-- Left whiskering on a representative is horizontal composition with `Homotopy.refl f`. -/
@[simp, grind =]
theorem mk_whiskerLeft (f : Path x y) {g g' : Path y z} (G : Path.Homotopy g g') :
    Track.whiskerLeft f (Track.mk G) = Track.mk ((Homotopy.refl f).hcomp G) := rfl

/-- Right whiskering of `η : Track f f'` by `g : Path y z`. -/
def whiskerRight {f f' : Path x y} (η : Track f f') (g : Path y z) :
    Track (f.trans g) (f'.trans g) := η.hcomp (Track.id g)

/-- Definitional unfolding of `Track.whiskerRight` as horizontal composition with `Track.id g`. -/
theorem whiskerRight_def {f f' : Path x y} (η : Track f f') (g : Path y z) :
    Track.whiskerRight η g = η.hcomp (Track.id g) := rfl

/-- Right whiskering on a representative is horizontal composition with `Homotopy.refl g`. -/
@[simp, grind =]
theorem mk_whiskerRight {f f' : Path x y} (F : Path.Homotopy f f') (g : Path y z) :
    Track.whiskerRight (Track.mk F) g = Track.mk (F.hcomp (Homotopy.refl g)) := rfl

/-- Casting a track along equalities of boundary paths. -/
def cast {p q p' q' : Path x y} (η : Track p q) (hp : p = p') (hq : q = q') : Track p' q' :=
  Quotient.map (fun F ↦ F.cast hp hq)
    (fun _ _ h ↦ Homotopy.TwoHomotopic.cast h (fun _ ↦ by simp) (fun _ ↦ by simp)) η

/-- Casting a track on a representative agrees with `Homotopy.cast`. -/
@[simp, grind =]
theorem mk_cast {p q p' q' : Path x y} (F : Path.Homotopy p q) (hp : p = p') (hq : q = q') :
    (Track.mk F).cast hp hq = Track.mk (F.cast hp hq) := rfl

/-- Casting a track along reflexivity equalities is the identity. -/
@[simp, grind =]
theorem cast_rfl_rfl {p q : Path x y} (η : Track p q) : η.cast rfl rfl = η := by
  induction η with | mk F => rfl

/-- Pushforward of a track along a continuous map `φ : C(X, Y)`. -/
def map {p q : Path x y} (η : Track p q) (φ : C(X, Y)) :
    Track (p.map φ.continuous) (q.map φ.continuous) :=
  Quotient.map (fun F ↦ F.map φ) (fun _ _ h ↦ Homotopy.TwoHomotopic.map h φ) η

/-- Pushforward of a track on a representative is `Homotopy.map`. -/
@[simp, grind =]
theorem mk_map {p q : Path x y} (F : Path.Homotopy p q) (φ : C(X, Y)) :
    (Track.mk F).map φ = Track.mk (F.map φ) := rfl

/-- Pushforward preserves the identity track. -/
@[simp, grind =]
theorem map_id_track (p : Path x y) (φ : C(X, Y)) :
    (Track.id p).map φ = Track.id (p.map φ.continuous) :=
  congrArg Track.mk (DFunLike.ext _ _ fun _ ↦ rfl)

/-- Pushforward preserves vertical composition of tracks. -/
@[simp, grind =]
theorem map_vcomp {p q r : Path x y} (η : Track p q) (θ : Track q r) (φ : C(X, Y)) :
    (η.vcomp θ).map φ = (η.map φ).vcomp (θ.map φ) := by
  induction η, θ using Track.ind₂ with | mk F G =>
  refine congrArg Track.mk (DFunLike.ext _ _ fun st ↦ ?_)
  simp only [Homotopy.map_apply, Function.comp_apply, Homotopy.trans_apply]; split_ifs <;> rfl

/-- Pushforward preserves vertical inversion of tracks. -/
@[simp, grind =]
theorem map_symm {p q : Path x y} (η : Track p q) (φ : C(X, Y)) :
    η.symm.map φ = (η.map φ).symm := by
  induction η with | mk F => exact congrArg Track.mk (DFunLike.ext _ _ fun _ ↦ rfl)

/-- Pushforward along the identity continuous map is casting along boundary path equalities. -/
@[simp, grind =]
theorem map_id_fun {p q : Path x y} (η : Track p q) :
    η.map (.id X) = η.cast (by ext; rfl) (by ext; rfl) := by
  induction η with | mk F => exact congrArg Track.mk (DFunLike.ext _ _ fun _ ↦ rfl)

/-- Functoriality of track pushforward under composition of continuous maps. -/
theorem map_comp_fun {p q : Path x y} (η : Track p q) (φ : C(X, Y)) (ψ : C(Y, Z)) :
    η.map (ψ.comp φ) = ((η.map φ).map ψ).cast (by ext; rfl) (by ext; rfl) := by
  induction η with | mk F => exact congrArg Track.mk (DFunLike.ext _ _ fun _ ↦ rfl)

/-- Canonical unit track `Path.refl x ⇒ p.trans p.symm`. -/
def reflTransSymm (p : Path x y) : Track (Path.refl x) (p.trans p.symm) :=
  Track.mk (Homotopy.reflTransSymm p)

/-- Canonical unit track `Path.refl y ⇒ p.symm.trans p`. -/
def reflSymmTrans (p : Path x y) : Track (Path.refl y) (p.symm.trans p) :=
  Track.mk (Homotopy.reflSymmTrans p)

end Track

/-! ### Convex Cube Parameter-Interpolation Engine -/

namespace Homotopy

/-- Relative path homotopy from `p` to `q` obtained by composing `Φ : C(Z, X)` and `α : C(I × I, Z)`
satisfying the four square-edge boundary conditions. -/
@[simps!]
def ofParameterMap {p q : Path x y} (Φ : C(Z, X)) (α : C(I × I, Z))
    (h₀ : ∀ t : I, Φ (α (0, t)) = p t) (h₁ : ∀ t : I, Φ (α (1, t)) = q t)
    (hleft : ∀ s : I, Φ (α (s, 0)) = x) (hright : ∀ s : I, Φ (α (s, 1)) = y) :
    Path.Homotopy p q where
  toContinuousMap := Φ.comp α
  map_zero_left := h₀
  map_one_left := h₁
  prop' s t ht := by
    rcases ht with rfl | ht
    · exact (hleft s).trans p.source.symm
    · rw [Set.mem_singleton_iff] at ht; subst ht; exact (hright s).trans p.target.symm

section ConvexEngine

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] {p q : Path x y} {D D₀ D₁ : Set E}

/-- Explicit path `2`-homotopy between `ofParameterMap Φ α` and `ofParameterMap Φ β` by affine
parameter interpolation `(1 - u) • α(s, t) + u • β(s, t)` inside a convex domain `D ⊆ E`. -/
def TwoHomotopy.ofConvexInterpolation (hD : Convex ℝ D) (hD₀ : Convex ℝ D₀) (hD₁ : Convex ℝ D₁)
    (Φ : C(D, X)) (hΦ₀ : ∀ d : D, (d : E) ∈ D₀ → Φ d = x) (hΦ₁ : ∀ d : D, (d : E) ∈ D₁ → Φ d = y)
    (α β : C(I × I, D)) (hαβ₀ : ∀ t : I, α (0, t) = β (0, t)) (hαβ₁ : ∀ t : I, α (1, t) = β (1, t))
    (hp : ∀ t : I, Φ (α (0, t)) = p t) (hq : ∀ t : I, Φ (α (1, t)) = q t)
    (hα₀ : ∀ s : I, (α (s, 0) : E) ∈ D₀) (hβ₀ : ∀ s : I, (β (s, 0) : E) ∈ D₀)
    (hα₁ : ∀ s : I, (α (s, 1) : E) ∈ D₁) (hβ₁ : ∀ s : I, (β (s, 1) : E) ∈ D₁) :
    TwoHomotopy
      (ofParameterMap Φ α hp hq (fun s ↦ hΦ₀ _ (hα₀ s)) (fun s ↦ hΦ₁ _ (hα₁ s)))
      (ofParameterMap Φ β (fun t ↦ by rw [← hαβ₀ t, hp t]) (fun t ↦ by rw [← hαβ₁ t, hq t])
        (fun s ↦ hΦ₀ _ (hβ₀ s)) (fun s ↦ hΦ₁ _ (hβ₁ s))) where
  toFun ust := Φ ⟨(1 - (ust.1 : ℝ)) • (α ust.2 : E) + (ust.1 : ℝ) • (β ust.2 : E),
    hD (α ust.2).2 (β ust.2).2 (unitInterval.one_sub_nonneg ust.1)
      (unitInterval.nonneg ust.1) (sub_add_cancel 1 (ust.1 : ℝ))⟩
  continuous_toFun := Φ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  map_zero_left _ := congrArg Φ (Subtype.ext (by simp))
  map_one_left _ := congrArg Φ (Subtype.ext (by simp))
  prop' u st hst := by
    rcases st with ⟨s, t⟩; rcases hst with h | h | h | h <;> dsimp at h ⊢
    · subst h; refine congrArg Φ (Subtype.ext ?_)
      dsimp; rw [hαβ₀ t, ← add_smul, sub_add_cancel, one_smul]
    · subst h; refine congrArg Φ (Subtype.ext ?_)
      dsimp; rw [hαβ₁ t, ← add_smul, sub_add_cancel, one_smul]
    · subst h
      exact (hΦ₀ _ (hD₀ (hα₀ s) (hβ₀ s) (unitInterval.one_sub_nonneg u)
        (unitInterval.nonneg u) (sub_add_cancel 1 (u : ℝ)))).trans (hΦ₀ _ (hα₀ s)).symm
    · subst h
      exact (hΦ₁ _ (hD₁ (hα₁ s) (hβ₁ s) (unitInterval.one_sub_nonneg u)
        (unitInterval.nonneg u) (sub_add_cancel 1 (u : ℝ)))).trans (hΦ₁ _ (hα₁ s)).symm

/-- **Convex Cube Parameter Interpolation**: two parameter maps `α, β : C(I × I, D)` into a convex
subset `D ⊆ E` agreeing at `s = 0, 1` and sending `t = 0, 1` into convex constant-value subsets
`D₀, D₁` induce `2`-homotopic relative path homotopies `Φ ∘ α` and `Φ ∘ β`. -/
theorem twoHomotopic_of_convex_interpolation (hD : Convex ℝ D) (hD₀ : Convex ℝ D₀)
    (hD₁ : Convex ℝ D₁) (Φ : C(D, X)) (hΦ₀ : ∀ d : D, (d : E) ∈ D₀ → Φ d = x)
    (hΦ₁ : ∀ d : D, (d : E) ∈ D₁ → Φ d = y) (α β : C(I × I, D))
    (hαβ₀ : ∀ t : I, α (0, t) = β (0, t)) (hαβ₁ : ∀ t : I, α (1, t) = β (1, t))
    (hp : ∀ t : I, Φ (α (0, t)) = p t) (hq : ∀ t : I, Φ (α (1, t)) = q t)
    (hα₀ : ∀ s : I, (α (s, 0) : E) ∈ D₀) (hβ₀ : ∀ s : I, (β (s, 0) : E) ∈ D₀)
    (hα₁ : ∀ s : I, (α (s, 1) : E) ∈ D₁) (hβ₁ : ∀ s : I, (β (s, 1) : E) ∈ D₁) :
    TwoHomotopic
      (ofParameterMap Φ α hp hq (fun s ↦ hΦ₀ _ (hα₀ s)) (fun s ↦ hΦ₁ _ (hα₁ s)))
      (ofParameterMap Φ β (fun t ↦ by rw [← hαβ₀ t, hp t]) (fun t ↦ by rw [← hαβ₁ t, hq t])
        (fun s ↦ hΦ₀ _ (hβ₀ s)) (fun s ↦ hΦ₁ _ (hβ₁ s))) :=
  ⟨TwoHomotopy.ofConvexInterpolation hD hD₀ hD₁ Φ hΦ₀ hΦ₁ α β hαβ₀ hαβ₁ hp hq hα₀ hβ₀ hα₁ hβ₁⟩

/-- Factored form of convex cube parameter interpolation for existing `F G : Path.Homotopy p q`. -/
theorem twoHomotopic_of_factor_convex {F G : Path.Homotopy p q}
    (hD : Convex ℝ D) (hD₀ : Convex ℝ D₀) (hD₁ : Convex ℝ D₁) (Φ : C(D, X))
    (hΦ₀ : ∀ d : D, (d : E) ∈ D₀ → Φ d = x) (hΦ₁ : ∀ d : D, (d : E) ∈ D₁ → Φ d = y)
    (α β : C(I × I, D)) (hF : ∀ w, F w = Φ (α w)) (hG : ∀ w, G w = Φ (β w))
    (hαβ₀ : ∀ t : I, α (0, t) = β (0, t)) (hαβ₁ : ∀ t : I, α (1, t) = β (1, t))
    (hα₀ : ∀ s : I, (α (s, 0) : E) ∈ D₀) (hβ₀ : ∀ s : I, (β (s, 0) : E) ∈ D₀)
    (hα₁ : ∀ s : I, (α (s, 1) : E) ∈ D₁) (hβ₁ : ∀ s : I, (β (s, 1) : E) ∈ D₁) :
    F.TwoHomotopic G :=
  (twoHomotopic_of_convex_interpolation hD hD₀ hD₁ Φ hΦ₀ hΦ₁ α β hαβ₀ hαβ₁
    (fun t ↦ (hF (0, t)).symm.trans (F.apply_zero t))
    (fun t ↦ (hF (1, t)).symm.trans (F.apply_one t))
    hα₀ hβ₀ hα₁ hβ₁).cast (fun w ↦ (hF w).symm) (fun w ↦ (hG w).symm)

end ConvexEngine

/-- **1D Specialization**: relative path homotopies factoring through `γ : Path x y` via
`α β : C(I × I, I)` agreeing at `s = 0, 1` and fixing `t = 0, 1` are `2`-homotopic. -/
theorem twoHomotopic_of_factor_path {p q : Path x y} {F G : Path.Homotopy p q}
    (γ : Path x y) (α β : C(I × I, I)) (hF : ∀ w, F w = γ (α w)) (hG : ∀ w, G w = γ (β w))
    (hαβ₀ : ∀ t : I, α (0, t) = β (0, t)) (hαβ₁ : ∀ t : I, α (1, t) = β (1, t))
    (hα₀ : ∀ s : I, α (s, 0) = 0) (hβ₀ : ∀ s : I, β (s, 0) = 0)
    (hα₁ : ∀ s : I, α (s, 1) = 1) (hβ₁ : ∀ s : I, β (s, 1) = 1) : F.TwoHomotopic G :=
  twoHomotopic_of_factor_convex (D := I) (D₀ := {(0 : ℝ)}) (D₁ := {(1 : ℝ)})
    (convex_Icc 0 1) (convex_singleton 0) (convex_singleton 1) γ.toContinuousMap
    (fun d hd ↦ by
      have hd' : d = 0 := Subtype.ext (Set.mem_singleton_iff.mp hd)
      subst hd'; exact γ.source)
    (fun d hd ↦ by
      have hd' : d = 1 := Subtype.ext (Set.mem_singleton_iff.mp hd)
      subst hd'; exact γ.target)
    α β hF hG hαβ₀ hαβ₁ (fun s ↦ by simp [hα₀ s]) (fun s ↦ by simp [hβ₀ s])
    (fun s ↦ by simp [hα₁ s]) (fun s ↦ by simp [hβ₁ s])

/-- **2D Specialization**: relative path homotopies factoring through `H : Path.Homotopy p' q'` via
`α β : C(I × I, I × I)` agreeing at `s = 0, 1` and fixing `t = 0, 1` on the second coordinate are
`2`-homotopic. -/
theorem twoHomotopic_of_factor_homotopy {p q p' q' : Path x y} {F G : Path.Homotopy p q}
    (H : Path.Homotopy p' q') (α β : C(I × I, I × I))
    (hF : ∀ w, F w = H (α w)) (hG : ∀ w, G w = H (β w))
    (hαβ₀ : ∀ t : I, α (0, t) = β (0, t)) (hαβ₁ : ∀ t : I, α (1, t) = β (1, t))
    (hα₀ : ∀ s : I, (α (s, 0)).2 = 0) (hβ₀ : ∀ s : I, (β (s, 0)).2 = 0)
    (hα₁ : ∀ s : I, (α (s, 1)).2 = 1) (hβ₁ : ∀ s : I, (β (s, 1)).2 = 1) : F.TwoHomotopic G := by
  let e : ↥((I : Set ℝ) ×ˢ (I : Set ℝ)) ≃ₜ I × I := Homeomorph.Set.prod I I
  refine twoHomotopic_of_factor_convex
    (D := (I : Set ℝ) ×ˢ (I : Set ℝ)) (D₀ := Set.univ ×ˢ {(0 : ℝ)}) (D₁ := Set.univ ×ˢ {(1 : ℝ)})
    ((convex_Icc 0 1).prod (convex_Icc 0 1)) (convex_univ.prod (convex_singleton 0))
    (convex_univ.prod (convex_singleton 1)) (H.toContinuousMap.comp (e : C(_, I × I)))
    (fun d hd ↦ by
      have hd₂ : (e d).2 = 0 := Subtype.ext hd.2
      change H (e d) = x; rw [← Prod.eta (e d), hd₂]; exact H.source _)
    (fun d hd ↦ by
      have hd₂ : (e d).2 = 1 := Subtype.ext hd.2
      change H (e d) = y; rw [← Prod.eta (e d), hd₂]; exact H.target _)
    ((e.symm : C(I × I, _)).comp α) ((e.symm : C(I × I, _)).comp β)
    (fun w ↦ by simp [hF w]) (fun w ↦ by simp [hG w])
    (fun t ↦ by simp [hαβ₀ t]) (fun t ↦ by simp [hαβ₁ t])
    (fun s ↦ ⟨trivial, by simpa [e] using congrArg Subtype.val (hα₀ s)⟩)
    (fun s ↦ ⟨trivial, by simpa [e] using congrArg Subtype.val (hβ₀ s)⟩)
    (fun s ↦ ⟨trivial, by simpa [e] using congrArg Subtype.val (hα₁ s)⟩)
    (fun s ↦ ⟨trivial, by simpa [e] using congrArg Subtype.val (hβ₁ s)⟩)

/-- Continuous unit-interval reparametrization `I → I` underlying `Path.Homotopy.transAssoc`. -/
def assocParam : C(I, I) :=
  ⟨fun t ↦ ⟨transAssocReparamAux t, transAssocReparamAux_mem_I t⟩, by fun_prop⟩

/-- Real value of `assocParam t` equals `transAssocReparamAux t`. -/
@[simp]
theorem coe_assocParam (t : I) : (assocParam t : ℝ) = transAssocReparamAux t := rfl

/-- `assocParam` fixes `0`. -/
@[simp]
theorem assocParam_zero : assocParam 0 = 0 := Subtype.ext transAssocReparamAux_zero

/-- `assocParam` fixes `1`. -/
@[simp]
theorem assocParam_one : assocParam 1 = 1 := Subtype.ext transAssocReparamAux_one

/-- Piecewise formula for `assocParam t` on `[0, 1 / 4]`. -/
theorem coe_assocParam_of_le_quarter {t : I} (h : (t : ℝ) ≤ 1 / 4) :
    (assocParam t : ℝ) = 2 * t := by
  rw [coe_assocParam, transAssocReparamAux, ite_eq_left h]

/-- Piecewise formula for `assocParam t` on `(1 / 4, 1 / 2]`. -/
theorem coe_assocParam_of_quarter_half {t : I} (h₁ : ¬ (t : ℝ) ≤ 1 / 4) (h₂ : (t : ℝ) ≤ 1 / 2) :
    (assocParam t : ℝ) = t + 1 / 4 := by
  rw [coe_assocParam, transAssocReparamAux, ite_eq_right h₁, ite_eq_left h₂]

/-- Piecewise formula for `assocParam t` on `(1 / 2, 1]`. -/
theorem coe_assocParam_of_gt_half {t : I} (h : ¬ (t : ℝ) ≤ 1 / 2) :
    (assocParam t : ℝ) = 1 / 2 * (t + 1) := by
  rw [coe_assocParam, transAssocReparamAux, ite_eq_right (by linarith), ite_eq_right h]

/-- Continuous unit-interval reparametrization `I → I` underlying `Path.Homotopy.transRefl`. -/
def transReflParam : C(I, I) :=
  ⟨fun t ↦ ⟨transReflReparamAux t, transReflReparamAux_mem_I t⟩, by fun_prop⟩

/-- Real value of `transReflParam t` equals `transReflReparamAux t`. -/
@[simp]
theorem coe_transReflParam (t : I) : (transReflParam t : ℝ) = transReflReparamAux t := rfl

/-- `transReflParam` fixes `0`. -/
@[simp]
theorem transReflParam_zero : transReflParam 0 = 0 := Subtype.ext transReflReparamAux_zero

/-- `transReflParam` fixes `1`. -/
@[simp]
theorem transReflParam_one : transReflParam 1 = 1 := Subtype.ext transReflReparamAux_one

/-- Piecewise formula for `transReflParam t` when `t ≤ 1 / 2`. -/
theorem transReflParam_of_le {t : I} (ht : (t : ℝ) ≤ 1 / 2) :
    transReflParam t = ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ :=
  Subtype.ext (by rw [coe_transReflParam, transReflReparamAux, ite_eq_left ht])

/-- `transReflParam t` is constantly `1` when `t > 1 / 2`. -/
theorem transReflParam_of_gt {t : I} (ht : ¬ (t : ℝ) ≤ 1 / 2) : transReflParam t = 1 :=
  Subtype.ext (by rw [coe_transReflParam, transReflReparamAux, ite_eq_right ht]; rfl)

/-- Continuous unit-interval reparametrization `I → I` underlying `Path.Homotopy.reflTrans`. -/
def reflTransParam : C(I, I) := ⟨fun t ↦ σ (transReflParam (σ t)), by fun_prop⟩

/-- Real value of `reflTransParam t` equals `1 - transReflReparamAux (σ t)`. -/
@[simp]
theorem coe_reflTransParam (t : I) :
    (reflTransParam t : ℝ) = 1 - transReflReparamAux (σ t) := rfl

/-- `reflTransParam` fixes `0`. -/
@[simp]
theorem reflTransParam_zero : reflTransParam 0 = 0 :=
  Subtype.ext (by simp [transReflReparamAux_one])

/-- `reflTransParam` fixes `1`. -/
@[simp]
theorem reflTransParam_one : reflTransParam 1 = 1 :=
  Subtype.ext (by simp [transReflReparamAux_zero])

/-- `reflTransParam t` is constantly `0` when `t ≤ 1 / 2`. -/
theorem reflTransParam_of_le {t : I} (ht : (t : ℝ) ≤ 1 / 2) : reflTransParam t = 0 :=
  Subtype.ext (by
    rw [coe_reflTransParam, transReflReparamAux]
    split_ifs with h <;> simp only [unitInterval.coe_symm_eq, Set.Icc.coe_zero] at h ⊢ <;>
      linarith)

/-- Piecewise formula for `reflTransParam t` when `t > 1 / 2`. -/
theorem reflTransParam_of_gt {t : I} (ht : ¬ (t : ℝ) ≤ 1 / 2) :
    reflTransParam t =
      ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩ :=
  Subtype.ext (by
    rw [coe_reflTransParam, transReflReparamAux]
    split_ifs with h <;> simp only [unitInterval.coe_symm_eq] at h ⊢ <;> linarith)

/-- Affine parameter homotopy `(s, t) ↦ (1 - s) * r(t) + s * t` from `r : C(I, I)` to `id`. -/
def affineInterp (r : C(I, I)) : C(I × I, I) where
  toFun st := ⟨(σ st.1 : ℝ) * r st.2 + (st.1 : ℝ) * st.2,
    show (σ st.1 : ℝ) • (r st.2 : ℝ) + (st.1 : ℝ) • (st.2 : ℝ) ∈ I from
      convex_Icc 0 1 (r st.2).2 st.2.2 (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- Real value of `affineInterp r (s, t)`. -/
@[simp]
theorem coe_affineInterp (r : C(I, I)) (st : I × I) :
    (affineInterp r st : ℝ) = (1 - (st.1 : ℝ)) * r st.2 + (st.1 : ℝ) * st.2 := by
  simp [affineInterp]

/-- **Naturality of Path Reparametrization up to `2`-Homotopy**: for `F : Path.Homotopy f g` and
`r : C(I, I)` fixing `0, 1`, if `Fᵣ (s, t) = F (s, r t)` and `R_f, R_g` follow `affineInterp r`,
then `Fᵣ.trans R_g` and `R_f.trans F` are `2`-homotopic. -/
theorem twoHomotopic_reparam_naturality {f g f' g' : Path x y}
    (F : Path.Homotopy f g) (Fᵣ : Path.Homotopy f' g')
    (R_f : Path.Homotopy f' f) (R_g : Path.Homotopy g' g)
    (r : C(I, I)) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1)
    (hFᵣ : ∀ s t : I, Fᵣ (s, t) = F (s, r t))
    (hRf : ∀ s t : I, R_f (s, t) = f (affineInterp r (s, t)))
    (hRg : ∀ s t : I, R_g (s, t) = g (affineInterp r (s, t))) :
    (Fᵣ.trans R_g).TwoHomotopic (R_f.trans F) := by
  let φ := affineInterp r
  have hφ₀ (t : I) : φ (0, t) = r t := Subtype.ext (by simp [φ])
  have hφ₁ (t : I) : φ (1, t) = t := Subtype.ext (by simp [φ])
  have hφl (s : I) : φ (s, 0) = 0 := Subtype.ext (by simp [φ, hr₀])
  have hφr (s : I) : φ (s, 1) = 1 := Subtype.ext (by simp [φ, hr₁])
  let α : C(I × I, I × I) :=
    ⟨fun st ↦ if (st.1 : ℝ) ≤ 1 / 2 then (unitIntervalDoubleLeft st.1, r st.2)
      else (1, φ (unitIntervalDoubleRight st.1, st.2)),
      continuous_if_le (continuous_subtype_val.comp continuous_fst) continuous_const
        (by fun_prop) (by fun_prop) fun st hst ↦ by
          rw [unitIntervalDoubleLeft_of_eq_half hst, unitIntervalDoubleRight_of_eq_half hst, hφ₀]⟩
  let β : C(I × I, I × I) :=
    ⟨fun st ↦ if (st.1 : ℝ) ≤ 1 / 2 then (0, φ (unitIntervalDoubleLeft st.1, st.2))
      else (unitIntervalDoubleRight st.1, st.2),
      continuous_if_le (continuous_subtype_val.comp continuous_fst) continuous_const
        (by fun_prop) (by fun_prop) fun st hst ↦ by
          rw [unitIntervalDoubleLeft_of_eq_half hst, unitIntervalDoubleRight_of_eq_half hst, hφ₁]⟩
  refine twoHomotopic_of_factor_homotopy F α β ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s, t⟩; rw [Homotopy.trans_apply]; dsimp [α]; split_ifs with hs
    · rw [unitIntervalDoubleLeft_of_le hs, hFᵣ]
    · rw [unitIntervalDoubleRight_of_gt hs, hRg]; exact (F.apply_one _).symm
  · rintro ⟨s, t⟩; rw [Homotopy.trans_apply]; dsimp [β]; split_ifs with hs
    · rw [unitIntervalDoubleLeft_of_le hs, hRf]; exact (F.apply_zero _).symm
    · rw [unitIntervalDoubleRight_of_gt hs]
  · intro t
    change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _)
    norm_num [hφ₀]
  · intro t
    change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _)
    norm_num [hφ₁]
  · intro s; dsimp [α]; split_ifs <;> simp [hr₀, hφl]
  · intro s; dsimp [β]; split_ifs <;> simp [hφl]
  · intro s; dsimp [α]; split_ifs <;> simp [hr₁, hφr]
  · intro s; dsimp [β]; split_ifs <;> simp [hφr]

end Homotopy

namespace Track

section ConvexConsequences

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] {p q : Path x y} {D D₀ D₁ : Set E}

/-- Track-level equality from convex cube parameter interpolation. -/
theorem mk_ofParameterMap_eq_of_convex (hD : Convex ℝ D) (hD₀ : Convex ℝ D₀) (hD₁ : Convex ℝ D₁)
    (Φ : C(D, X)) (hΦ₀ : ∀ d : D, (d : E) ∈ D₀ → Φ d = x) (hΦ₁ : ∀ d : D, (d : E) ∈ D₁ → Φ d = y)
    (α β : C(I × I, D)) (hαβ₀ : ∀ t : I, α (0, t) = β (0, t)) (hαβ₁ : ∀ t : I, α (1, t) = β (1, t))
    (hp : ∀ t : I, Φ (α (0, t)) = p t) (hq : ∀ t : I, Φ (α (1, t)) = q t)
    (hα₀ : ∀ s : I, (α (s, 0) : E) ∈ D₀) (hβ₀ : ∀ s : I, (β (s, 0) : E) ∈ D₀)
    (hα₁ : ∀ s : I, (α (s, 1) : E) ∈ D₁) (hβ₁ : ∀ s : I, (β (s, 1) : E) ∈ D₁) :
    Track.mk (Homotopy.ofParameterMap Φ α hp hq
      (fun s ↦ hΦ₀ _ (hα₀ s)) (fun s ↦ hΦ₁ _ (hα₁ s))) =
    Track.mk (Homotopy.ofParameterMap Φ β
      (fun t ↦ by rw [← hαβ₀ t, hp t]) (fun t ↦ by rw [← hαβ₁ t, hq t])
      (fun s ↦ hΦ₀ _ (hβ₀ s)) (fun s ↦ hΦ₁ _ (hβ₁ s))) :=
  mk_eq_mk_iff.mpr <| Homotopy.twoHomotopic_of_convex_interpolation
    hD hD₀ hD₁ Φ hΦ₀ hΦ₁ α β hαβ₀ hαβ₁ hp hq hα₀ hβ₀ hα₁ hβ₁

/-- Factored track-level equality from convex cube parameter interpolation. -/
theorem mk_eq_mk_of_factor_convex {F G : Path.Homotopy p q}
    (hD : Convex ℝ D) (hD₀ : Convex ℝ D₀) (hD₁ : Convex ℝ D₁) (Φ : C(D, X))
    (hΦ₀ : ∀ d : D, (d : E) ∈ D₀ → Φ d = x) (hΦ₁ : ∀ d : D, (d : E) ∈ D₁ → Φ d = y)
    (α β : C(I × I, D)) (hF : ∀ w, F w = Φ (α w)) (hG : ∀ w, G w = Φ (β w))
    (hαβ₀ : ∀ t : I, α (0, t) = β (0, t)) (hαβ₁ : ∀ t : I, α (1, t) = β (1, t))
    (hα₀ : ∀ s : I, (α (s, 0) : E) ∈ D₀) (hβ₀ : ∀ s : I, (β (s, 0) : E) ∈ D₀)
    (hα₁ : ∀ s : I, (α (s, 1) : E) ∈ D₁) (hβ₁ : ∀ s : I, (β (s, 1) : E) ∈ D₁) :
    Track.mk F = Track.mk G :=
  mk_eq_mk_iff.mpr <| Homotopy.twoHomotopic_of_factor_convex
    hD hD₀ hD₁ Φ hΦ₀ hΦ₁ α β hF hG hαβ₀ hαβ₁ hα₀ hβ₀ hα₁ hβ₁

end ConvexConsequences

private lemma mk_eq_mk_of_vertical_reparam {p q p' q' : Path x y}
    {F G : Path.Homotopy p q} (H : Path.Homotopy p' q') (φ ψ : C(I, I))
    (hF : ∀ s t : I, F (s, t) = H (φ s, t)) (hG : ∀ s t : I, G (s, t) = H (ψ s, t))
    (h₀ : φ 0 = ψ 0) (h₁ : φ 1 = ψ 1) : Track.mk F = Track.mk G :=
  mk_eq_mk_iff.mpr <| Homotopy.twoHomotopic_of_factor_homotopy H
    (φ.prodMap (.id I)) (ψ.prodMap (.id I)) (fun ⟨s, t⟩ ↦ hF s t) (fun ⟨s, t⟩ ↦ hG s t)
    (fun _ ↦ Prod.ext h₀ rfl) (fun _ ↦ Prod.ext h₁ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Left identity law for vertical track composition. -/
@[simp, grind =]
theorem id_vcomp {p q : Path x y} (η : Track p q) : (Track.id p).vcomp η = η := by
  induction η with | mk F =>
  refine mk_eq_mk_of_vertical_reparam F Homotopy.reflTransParam (.id I) (fun s t ↦ ?_)
    (fun _ _ ↦ rfl) Homotopy.reflTransParam_zero Homotopy.reflTransParam_one
  rw [Homotopy.trans_apply]; split_ifs with h
  · rw [Homotopy.reflTransParam_of_le h]; simp
  · rw [Homotopy.reflTransParam_of_gt h]

/-- Right identity law for vertical track composition. -/
@[simp, grind =]
theorem vcomp_id {p q : Path x y} (η : Track p q) : η.vcomp (Track.id q) = η := by
  induction η with | mk F =>
  refine mk_eq_mk_of_vertical_reparam F Homotopy.transReflParam (.id I) (fun s t ↦ ?_)
    (fun _ _ ↦ rfl) Homotopy.transReflParam_zero Homotopy.transReflParam_one
  rw [Homotopy.trans_apply]; split_ifs with h
  · rw [Homotopy.transReflParam_of_le h]
  · rw [Homotopy.transReflParam_of_gt h]; simp

/-- Associativity of vertical track composition. -/
@[simp, grind _=_]
theorem vcomp_assoc {p q r w : Path x y} (η₁ : Track p q) (η₂ : Track q r) (η₃ : Track r w) :
    (η₁.vcomp η₂).vcomp η₃ = η₁.vcomp (η₂.vcomp η₃) := by
  induction η₁, η₂, η₃ using Track.ind₃ with | mk F G H =>
  refine mk_eq_mk_of_vertical_reparam (F.trans (G.trans H)) Homotopy.assocParam (.id I)
    (fun s t ↦ ?_) (fun _ _ ↦ rfl) Homotopy.assocParam_zero Homotopy.assocParam_one
  simp only [Homotopy.trans_apply, Homotopy.coe_assocParam, Homotopy.transAssocReparamAux]
  split_ifs with h₁ h₂ h₃ h₄ h₅ <;>
    first
    | (exfalso; linarith [s.2.1, s.2.2])
    | rfl
    | exact congrArg _ (Prod.ext (Subtype.ext (by dsimp; ring)) rfl)

/-- Right inverse law for vertical track composition. -/
@[simp, grind =]
theorem vcomp_symm {p q : Path x y} (η : Track p q) : η.vcomp η.symm = Track.id p := by
  induction η with | mk F =>
  let φ : C(I, I) :=
    ⟨fun s ↦ if (s : ℝ) ≤ 1 / 2 then unitIntervalDoubleLeft s
      else σ (unitIntervalDoubleRight s),
      continuous_if_le continuous_subtype_val continuous_const (by fun_prop) (by fun_prop)
        fun s hs ↦ by
          rw [unitIntervalDoubleLeft_of_eq_half hs, unitIntervalDoubleRight_of_eq_half hs]; simp⟩
  refine mk_eq_mk_of_vertical_reparam F φ (ContinuousMap.const I 0) (fun s t ↦ ?_)
    (fun _ t ↦ (F.apply_zero t).symm) (Subtype.ext (by norm_num [φ]))
    (Subtype.ext (by norm_num [φ]))
  rw [Homotopy.trans_apply]; dsimp [φ]; split_ifs with h
  · rw [unitIntervalDoubleLeft_of_le h]
  · rw [unitIntervalDoubleRight_of_gt h]; rfl

/-- Left inverse law for vertical track composition. -/
@[simp, grind =]
theorem symm_vcomp {p q : Path x y} (η : Track p q) : η.symm.vcomp η = Track.id q := by
  simpa using vcomp_symm η.symm

/-- Horizontal composition of identity tracks is the identity track on the concatenated path. -/
@[simp, grind =]
theorem hcomp_id (f : Path x y) (g : Path y z) :
    (Track.id f).hcomp (Track.id g) = Track.id (f.trans g) := by
  refine congrArg Track.mk (DFunLike.ext _ _ fun ⟨s, t⟩ ↦ ?_)
  rw [Homotopy.hcomp_apply]; change _ = (f.trans g) t; rw [Path.trans_apply]; split_ifs <;> rfl

/-- Strict middle-four interchange for horizontal and vertical compositions of tracks. -/
theorem vcomp_hcomp_vcomp {f₁ f₂ f₃ : Path x y} {g₁ g₂ g₃ : Path y z}
    (η₁ : Track f₁ f₂) (η₂ : Track f₂ f₃) (θ₁ : Track g₁ g₂) (θ₂ : Track g₂ g₃) :
    (η₁.vcomp η₂).hcomp (θ₁.vcomp θ₂) = (η₁.hcomp θ₁).vcomp (η₂.hcomp θ₂) := by
  induction η₁ with | mk F₁ => induction η₂ with | mk F₂ =>
  induction θ₁ with | mk G₁ => induction θ₂ with | mk G₂ =>
  refine congrArg Track.mk (DFunLike.ext _ _ fun ⟨s, t⟩ ↦ ?_)
  simp only [Homotopy.hcomp_apply, Homotopy.trans_apply, Homotopy.eval_apply,
    ContinuousMap.Homotopy.curry_apply, ContinuousMap.HomotopyWith.coe_toHomotopy]
  split_ifs <;> rfl

/-- First interchange decomposition: `(f ◁ θ) ≫ (η ▷ g') = η ⋆ₕ θ`. -/
theorem whiskerLeft_vcomp_whiskerRight {f f' : Path x y} {g g' : Path y z}
    (η : Track f f') (θ : Track g g') :
    (Track.whiskerLeft f θ).vcomp (Track.whiskerRight η g') = η.hcomp θ := by
  rw [whiskerLeft_def, whiskerRight_def, ← vcomp_hcomp_vcomp, id_vcomp, vcomp_id]

/-- Second interchange decomposition: `(η ▷ g) ≫ (f' ◁ θ) = η ⋆ₕ θ`. -/
theorem whiskerRight_vcomp_whiskerLeft {f f' : Path x y} {g g' : Path y z}
    (η : Track f f') (θ : Track g g') :
    (Track.whiskerRight η g).vcomp (Track.whiskerLeft f' θ) = η.hcomp θ := by
  rw [whiskerLeft_def, whiskerRight_def, ← vcomp_hcomp_vcomp, vcomp_id, id_vcomp]

/-- Left whiskering preserves the identity track. -/
@[simp, grind =]
theorem whiskerLeft_id_track (f : Path x y) (g : Path y z) :
    Track.whiskerLeft f (Track.id g) = Track.id (f.trans g) := hcomp_id f g

/-- Right whiskering preserves the identity track. -/
@[simp, grind =]
theorem whiskerRight_id_track (f : Path x y) (g : Path y z) :
    Track.whiskerRight (Track.id f) g = Track.id (f.trans g) := hcomp_id f g

/-- Left whiskering distributes over vertical track composition. -/
@[simp, grind =]
theorem whiskerLeft_vcomp (f : Path x y) {g₁ g₂ g₃ : Path y z}
    (θ₁ : Track g₁ g₂) (θ₂ : Track g₂ g₃) :
    Track.whiskerLeft f (θ₁.vcomp θ₂) =
      (Track.whiskerLeft f θ₁).vcomp (Track.whiskerLeft f θ₂) := by
  rw [whiskerLeft_def, whiskerLeft_def, whiskerLeft_def, ← vcomp_hcomp_vcomp, id_vcomp]

/-- Right whiskering distributes over vertical track composition. -/
@[simp, grind =]
theorem vcomp_whiskerRight {f₁ f₂ f₃ : Path x y} (η₁ : Track f₁ f₂) (η₂ : Track f₂ f₃)
    (g : Path y z) :
    Track.whiskerRight (η₁.vcomp η₂) g =
      (Track.whiskerRight η₁ g).vcomp (Track.whiskerRight η₂ g) := by
  rw [whiskerRight_def, whiskerRight_def, whiskerRight_def, ← vcomp_hcomp_vcomp, id_vcomp]

/-- Pushforward compatibility of `Track.hcomp` along `φ : C(X, Y)`. -/
theorem map_hcomp {f f' : Path x y} {g g' : Path y z} (η : Track f f') (θ : Track g g')
    (φ : C(X, Y)) :
    (η.hcomp θ).map φ = ((η.map φ).hcomp (θ.map φ)).cast
      (f.map_trans g φ.continuous).symm (f'.map_trans g' φ.continuous).symm := by
  induction η, θ using Track.ind₂ with | mk F G =>
  refine congrArg Track.mk (DFunLike.ext _ _ fun ⟨s, t⟩ ↦ ?_)
  simp only [Homotopy.map_apply, Function.comp_apply, Homotopy.cast_apply, Homotopy.hcomp_apply]
  split_ifs <;> rfl

end Track

end Homotopy

end Path

end
