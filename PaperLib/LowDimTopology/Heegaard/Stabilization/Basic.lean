module

public import TauCeti.LowDimTopology.Heegaard.Domain

/-!
# Index-One Punctured-Torus Stabilization: Core Data and Euler Normalization

This module defines index-one punctured-torus stabilization on finite Heegaard intersection systems
(`TauCeti.HeegaardIntersectionSystem`) and pointed Heegaard region incidence systems
(`TauCeti.HeegaardRegionSystem`):

1. **Intersection-system stabilization (`HeegaardIntersectionSystem.stabilize`)**: adjoins a single
   transverse self-crossing `none : Option Point` on `(Fin.last n, Fin.last n)` while shifting the
   original curves via `Fin.castSucc`, constructs the explicit generator bijection
   `stabilizeGeneratorEquiv : (stabilize D).Generator ≃ D.Generator`, and identifies the stabilized
   generator `0`-chain `generatorChain_stabilizeGeneratorEquiv_symm`.
2. **Region-system stabilization and Euler normalization (`HeegaardRegionSystem.stabilize`,
   `stabilizeChi`)**: forms a connected sum with a punctured torus inside a chosen region `r₀`,
   updates region Euler characteristics via
   `stabilizeChi H χ r₀ := Function.update χ r₀ (χ r₀ - 1)`,
   and proves preservation of the closed-surface genus-`n` Euler normalization
   `∑ r, χ r - #(α ∩ β) = 2 - 2n`.

## Main declarations

- `HeegaardIntersectionSystem.stabilize`,
  `HeegaardIntersectionSystem.stabilize_def`,
  `HeegaardIntersectionSystem.unstabilizePoint`,
  `HeegaardIntersectionSystem.unstabilizePerm`,
  `HeegaardIntersectionSystem.unstabilizeGenerator`,
  `HeegaardIntersectionSystem.stabilizeGenerator`,
  `HeegaardIntersectionSystem.stabilizeGeneratorEquiv`,
  `HeegaardIntersectionSystem.card_generator_stabilize`,
  `HeegaardIntersectionSystem.generatorChain_stabilizeGeneratorEquiv_symm`.
- `HeegaardRegionSystem.optionCongr_isCycleOn_stabilize`,
  `HeegaardRegionSystem.stabilize`,
  `HeegaardRegionSystem.stabilizeGeneratorEquiv`,
  `HeegaardRegionSystem.stabilizeChi`,
  `HeegaardRegionSystem.sum_stabilizeChi`,
  `HeegaardRegionSystem.sum_stabilizeChi_sub_card`,
  `HeegaardRegionSystem.sum_stabilizeChi_sub_card_eq_two_sub_two_mul`.
-/

@[expose] public section

namespace HeegaardIntersectionSystem

open TauCeti
open TauCeti.HeegaardIntersectionSystem (Generator generatorOf_val point_apply)

section Stabilize

variable {n : ℕ} {Point : Type*} (D : HeegaardIntersectionSystem n Point)

/-- Index-one punctured-torus stabilization of finite Heegaard intersection data `D`: adjoins a
single transverse crossing `none : Option Point` on `(Fin.last n, Fin.last n)`, while embedding the
original curve indices via `Fin.castSucc`. -/
def stabilize : HeegaardIntersectionSystem (n + 1) (Option Point) where
  pointFintype := @instFintypeOption Point D.pointFintype
  alpha := Option.elim' (Fin.last n) (fun p ↦ (D.alpha p).castSucc)
  beta := Option.elim' (Fin.last n) (fun p ↦ (D.beta p).castSucc)

/-- Defining formula for `HeegaardIntersectionSystem.stabilize`. -/
theorem stabilize_def :
    stabilize D =
      { pointFintype := @instFintypeOption Point D.pointFintype
        alpha := Option.elim' (Fin.last n) (fun p ↦ (D.alpha p).castSucc)
        beta := Option.elim' (Fin.last n) (fun p ↦ (D.beta p).castSucc) } := rfl

/-- The stabilized `α`-curve label of the new crossing `none` is `Fin.last n`. -/
@[simp, grind =] theorem stabilize_alpha_none : (stabilize D).alpha none = Fin.last n := rfl

/-- The stabilized `α`-curve label of an original crossing `some p` is `(D.alpha p).castSucc`. -/
@[simp, grind =] theorem stabilize_alpha_some (p : Point) :
    (stabilize D).alpha (some p) = (D.alpha p).castSucc := rfl

/-- The stabilized `β`-curve label of the new crossing `none` is `Fin.last n`. -/
@[simp, grind =] theorem stabilize_beta_none : (stabilize D).beta none = Fin.last n := rfl

/-- The stabilized `β`-curve label of an original crossing `some p` is `(D.beta p).castSucc`. -/
@[simp, grind =] theorem stabilize_beta_some (p : Point) :
    (stabilize D).beta (some p) = (D.beta p).castSucc := rfl

/-- On the newly adjoined curve `Fin.last n`, every generator of `stabilize D` chooses `none`. -/
@[simp, grind =]
theorem val_stabilize_last (g : (stabilize D).Generator) :
    (g.2 (Fin.last n) : Option Point) = none := by
  have hα := (stabilize D).alpha_coe g (Fin.last n)
  cases hp : (g.2 (Fin.last n) : Option Point) with
  | none => rfl
  | some p => rw [hp, stabilize_alpha_some] at hα; exact absurd hα (Fin.castSucc_ne_last _)

/-- On `Fin.last n`, `point` of every generator of `stabilize D` equals `none`. -/
theorem point_stabilize_last (g : (stabilize D).Generator) :
    (stabilize D).point g (Fin.last n) = none := by
  rw [point_apply, val_stabilize_last]

/-- Every stabilized generator fixes `Fin.last n` under its curve-matching permutation. -/
@[simp, grind =]
theorem fst_stabilize_last (g : (stabilize D).Generator) :
    g.1 (Fin.last n) = Fin.last n := by
  have hβ := (stabilize D).beta_coe g (Fin.last n)
  rw [val_stabilize_last, stabilize_beta_none] at hβ
  exact hβ.symm

/-- From a stabilized generator `g`, extract the `Point` chosen on curve `i.castSucc`. -/
def unstabilizePoint (g : (stabilize D).Generator) (i : Fin n) : Point :=
  match hp : (g.2 i.castSucc : Option Point) with
  | some p => p
  | none => False.elim <| by
      have hα := (stabilize D).alpha_coe g i.castSucc
      rw [hp, stabilize_alpha_none] at hα
      exact Fin.castSucc_ne_last i hα.symm

/-- Wrapping `unstabilizePoint D g i` in `Option.some` recovers the `i.castSucc`-coordinate of
`g`. -/
@[simp, grind =]
theorem some_unstabilizePoint (g : (stabilize D).Generator) (i : Fin n) :
    some (unstabilizePoint D g i) = (g.2 i.castSucc : Option Point) := by
  dsimp only [unstabilizePoint]
  split
  · rename_i p hp; exact hp.symm
  · rename_i hp
    exfalso
    have hα := (stabilize D).alpha_coe g i.castSucc
    rw [hp, stabilize_alpha_none] at hα
    exact Fin.castSucc_ne_last i hα.symm

/-- The unstabilized point on `i.castSucc` lies on `α`-curve `i`. -/
@[simp, grind =]
theorem alpha_unstabilizePoint (g : (stabilize D).Generator) (i : Fin n) :
    D.alpha (unstabilizePoint D g i) = i := by
  have hα := (stabilize D).alpha_coe g i.castSucc
  rw [← some_unstabilizePoint D g i, stabilize_alpha_some] at hα
  exact Fin.castSucc_injective _ hα

/-- Restrict a permutation of `Fin (n + 1)` fixing `Fin.last n` to a permutation of `Fin n`. -/
def unstabilizePerm (σ : Equiv.Perm (Fin (n + 1))) (hlast : σ (Fin.last n) = Fin.last n) :
    Equiv.Perm (Fin n) where
  toFun i :=
    have hne : σ i.castSucc ≠ Fin.last n := fun h ↦
      Fin.castSucc_ne_last i (σ.injective (h.trans hlast.symm))
    (σ i.castSucc).castLT (Fin.val_lt_last hne)
  invFun j :=
    have hne : σ.symm j.castSucc ≠ Fin.last n := fun h ↦
      Fin.castSucc_ne_last j ((σ.symm_apply_eq.mp h).trans hlast)
    (σ.symm j.castSucc).castLT (Fin.val_lt_last hne)
  left_inv i := by simp
  right_inv j := by simp

/-- Embedding `unstabilizePerm σ hlast i` via `Fin.castSucc` recovers `σ i.castSucc`. -/
@[simp, grind =]
theorem castSucc_unstabilizePerm (σ : Equiv.Perm (Fin (n + 1)))
    (hlast : σ (Fin.last n) = Fin.last n) (i : Fin n) :
    (unstabilizePerm σ hlast i).castSucc = σ i.castSucc := by
  simp [unstabilizePerm]

/-- Drop the forced crossing `none` on `Fin.last n` from a generator of `stabilize D`. -/
def unstabilizeGenerator (g : (stabilize D).Generator) : D.Generator :=
  D.generatorOf (unstabilizePerm g.1 (fst_stabilize_last D g)) (unstabilizePoint D g)
    (alpha_unstabilizePoint D g) fun i ↦ by
      apply Fin.castSucc_injective n
      have hβ := (stabilize D).beta_coe g i.castSucc
      rw [← some_unstabilizePoint D g i, stabilize_beta_some] at hβ
      exact hβ.trans (castSucc_unstabilizePerm g.1 (fst_stabilize_last D g) i).symm

/-- Lift a generator of `D` to `stabilize D` by choosing `none` on `Fin.last n`. -/
def stabilizeGenerator (x : D.Generator) : (stabilize D).Generator :=
  (stabilize D).generatorOf (finSuccEquivLast.symm.permCongr x.1.optionCongr)
    (Fin.lastCases none (fun i ↦ some (D.point x i)))
    (fun k ↦ Fin.lastCases (by simp) (fun i ↦ by simp) k)
    (fun k ↦ Fin.lastCases (by simp) (fun i ↦ by simp) k)

/-- Explicit bijection between generators of `stabilize D` and generators of `D`, dropping and
adjoining the forced intersection point `none` on `Fin.last n`. -/
def stabilizeGeneratorEquiv : (stabilize D).Generator ≃ D.Generator where
  toFun := unstabilizeGenerator D
  invFun := stabilizeGenerator D
  left_inv g := Generator.ext (stabilize D) fun k ↦ Fin.lastCases (by simp [stabilizeGenerator])
    (fun i ↦ by simp [stabilizeGenerator, unstabilizeGenerator]) k
  right_inv x := Generator.ext D fun i ↦ Option.some_injective _ <| by
    simp only [unstabilizeGenerator, generatorOf_val, some_unstabilizePoint]
    simp [stabilizeGenerator]

/-- Forward evaluation of `stabilizeGeneratorEquiv`. -/
theorem stabilizeGeneratorEquiv_apply (g : (stabilize D).Generator) :
    stabilizeGeneratorEquiv D g = unstabilizeGenerator D g := rfl

/-- Inverse evaluation of `stabilizeGeneratorEquiv`. -/
theorem stabilizeGeneratorEquiv_symm_apply (x : D.Generator) :
    (stabilizeGeneratorEquiv D).symm x = stabilizeGenerator D x := rfl

/-- The `i`-th intersection point of `stabilizeGeneratorEquiv D g` is `unstabilizePoint D g i`.
-/
@[simp, grind =]
theorem val_stabilizeGeneratorEquiv_apply (g : (stabilize D).Generator) (i : Fin n) :
    ((stabilizeGeneratorEquiv D g).2 i : Point) = unstabilizePoint D g i := by
  simp [stabilizeGeneratorEquiv_apply, unstabilizeGenerator]

/-- The `i.castSucc`-coordinate of `(stabilizeGeneratorEquiv D).symm x` is `some (x.2 i)`. -/
@[simp, grind =]
theorem val_stabilizeGeneratorEquiv_symm_castSucc (x : D.Generator) (i : Fin n) :
    (((stabilizeGeneratorEquiv D).symm x).2 i.castSucc : Option Point) = some (x.2 i : Point) := by
  simp [stabilizeGeneratorEquiv_symm_apply, stabilizeGenerator]

/-- On an original curve `i.castSucc`, `(stabilizeGeneratorEquiv D).symm x` chooses
`some (D.point x i)`. -/
theorem point_stabilizeGeneratorEquiv_symm_castSucc (x : D.Generator) (i : Fin n) :
    (stabilize D).point ((stabilizeGeneratorEquiv D).symm x) i.castSucc = some (D.point x i) := by
  simp

/-- On the new curve `Fin.last n`, `(stabilizeGeneratorEquiv D).symm x` chooses `none`. -/
theorem point_stabilizeGeneratorEquiv_symm_last (x : D.Generator) :
    (stabilize D).point ((stabilizeGeneratorEquiv D).symm x) (Fin.last n) = none := by simp

/-- Stabilization preserves the number of Heegaard generators. -/
theorem card_generator_stabilize :
    Fintype.card (stabilize D).Generator = Fintype.card D.Generator :=
  Fintype.card_congr (stabilizeGeneratorEquiv D)

/-- The `0`-chain of `(stabilizeGeneratorEquiv D).symm x` has coefficient `1` at `none` and
coincides with `D.generatorChain x` on `some p`. -/
@[simp, grind =]
theorem generatorChain_stabilizeGeneratorEquiv_symm (x : D.Generator) :
    (stabilize D).generatorChain ((stabilizeGeneratorEquiv D).symm x) =
      Option.elim' 1 (D.generatorChain x) := by
  classical
  ext (_ | p) <;> simp

/-- At `none`, the `0`-chain of `(stabilizeGeneratorEquiv D).symm x` equals `1`. -/
theorem generatorChain_stabilizeGeneratorEquiv_symm_none (x : D.Generator) :
    (stabilize D).generatorChain ((stabilizeGeneratorEquiv D).symm x) none = 1 := by simp

/-- At `some p`, the `0`-chain of `(stabilizeGeneratorEquiv D).symm x` equals
`D.generatorChain x p`. -/
theorem generatorChain_stabilizeGeneratorEquiv_symm_some (x : D.Generator) (p : Point) :
    (stabilize D).generatorChain ((stabilizeGeneratorEquiv D).symm x) (some p) =
      D.generatorChain x p := by simp

end Stabilize

end HeegaardIntersectionSystem

namespace HeegaardRegionSystem

open TauCeti

section StabilizeDef

variable {n : ℕ} {Point : Type*} {Region : Type*} {Basepoint : Type*}
  (H : HeegaardRegionSystem n Point Region Basepoint)

/-- Lift a fiberwise single-cycle permutation along `Equiv.optionCongr`, making `none` a singleton
cycle on `Fin.last n`. -/
theorem optionCongr_isCycleOn_stabilize {σ : Equiv.Perm Point} {f : Point → Fin n}
    (hσ : ∀ i : Fin n, σ.IsCycleOn {p | f p = i}) (k : Fin (n + 1)) :
    Equiv.Perm.IsCycleOn σ.optionCongr
      {q : Option Point | Option.elim' (Fin.last n) (fun p ↦ (f p).castSucc) q = k} := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · have hset :
        {q : Option Point |
          Option.elim' (Fin.last n) (fun p ↦ (f p).castSucc) q = Fin.last n} = {none} := by
      ext (_ | p) <;> simp [Fin.castSucc_ne_last]
    rw [hset, Equiv.Perm.isCycleOn_singleton]; rfl
  · have hset :
        {q : Option Point |
          Option.elim' (Fin.last n) (fun p ↦ (f p).castSucc) q = i.castSucc} =
        Option.some '' {p : Point | f p = i} := by
      ext (_ | p) <;> simp [Ne.symm (Fin.castSucc_ne_last i)]
    rw [hset]
    refine ⟨⟨?_, σ.optionCongr.injective.injOn, ?_⟩, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩; exact ⟨σ p, (hσ i).1.mapsTo hp, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, hq, rfl⟩ := (hσ i).1.surjOn hp
      exact ⟨some q, ⟨q, hq, rfl⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ((hσ i).2 hp hq).map (g := Option.some) (fun _ ↦ rfl)

/-- Index-one punctured-torus stabilization of a pointed Heegaard region incidence system `H` at a
chosen region `r₀ : Region`. Adjoins a single crossing `none : Option Point` on `(Fin.last n,
Fin.last n)`, forming self-loops with all four local arc sides labeled by `r₀`, while extending
`alphaNext` and `betaNext` via `Equiv.optionCongr` and preserving `basepoint`. -/
def stabilize (r₀ : Region) : HeegaardRegionSystem (n + 1) (Option Point) Region Basepoint where
  toHeegaardIntersectionSystem :=
    _root_.HeegaardIntersectionSystem.stabilize H.toHeegaardIntersectionSystem
  alphaNext := H.alphaNext.optionCongr
  alphaNext_isCycleOn := optionCongr_isCycleOn_stabilize H.alphaNext_isCycleOn
  betaNext := H.betaNext.optionCongr
  betaNext_isCycleOn := optionCongr_isCycleOn_stabilize H.betaNext_isCycleOn
  alphaLeft := Option.elim' r₀ H.alphaLeft
  alphaRight := Option.elim' r₀ H.alphaRight
  betaLeft := Option.elim' r₀ H.betaLeft
  betaRight := Option.elim' r₀ H.betaRight
  regionNonempty := H.regionNonempty
  crossingCompatible := fun q ↦ match q with
    | none => Or.inl ⟨rfl, rfl, rfl, rfl⟩
    | some p => (H.crossingCompatible p).imp (fun h ↦ h) (fun h ↦ h)
  regionCovered := fun r ↦ match H.regionCovered r with
    | Or.inl ⟨p, hp⟩ => Or.inl ⟨some p, hp⟩
    | Or.inr ⟨_, _⟩ => Or.inl ⟨none, Or.inl (Subsingleton.elim r₀ r)⟩
  basepoint := H.basepoint

/-- Underlying intersection system of `stabilize H r₀`. -/
theorem toHeegaardIntersectionSystem_stabilize (r₀ : Region) :
    (stabilize H r₀).toHeegaardIntersectionSystem =
      _root_.HeegaardIntersectionSystem.stabilize H.toHeegaardIntersectionSystem := rfl

/-- Explicit bijection between generators of `stabilize H r₀` and generators of `H`. -/
abbrev stabilizeGeneratorEquiv (r₀ : Region) : (stabilize H r₀).Generator ≃ H.Generator :=
  _root_.HeegaardIntersectionSystem.stabilizeGeneratorEquiv H.toHeegaardIntersectionSystem

/-- The stabilized `α`-arc successor fixes the new self-crossing `none`. -/
@[simp, grind =] theorem stabilize_alphaNext_none (r₀ : Region) :
    (stabilize H r₀).alphaNext none = none := rfl

/-- On original crossings `some p`, the stabilized `α`-arc successor agrees with `H.alphaNext`. -/
@[simp, grind =] theorem stabilize_alphaNext_some (r₀ : Region) (p : Point) :
    (stabilize H r₀).alphaNext (some p) = some (H.alphaNext p) := rfl

/-- The stabilized `α`-arc predecessor fixes the new self-crossing `none`. -/
@[simp, grind =] theorem stabilize_alphaNext_symm_none (r₀ : Region) :
    (stabilize H r₀).alphaNext.symm none = none := rfl

/-- On original crossings `some p`, the stabilized `α`-arc predecessor agrees with
`H.alphaNext.symm`. -/
@[simp, grind =] theorem stabilize_alphaNext_symm_some (r₀ : Region) (p : Point) :
    (stabilize H r₀).alphaNext.symm (some p) = some (H.alphaNext.symm p) := rfl

/-- The stabilized `β`-arc successor fixes the new self-crossing `none`. -/
@[simp, grind =] theorem stabilize_betaNext_none (r₀ : Region) :
    (stabilize H r₀).betaNext none = none := rfl

/-- On original crossings `some p`, the stabilized `β`-arc successor agrees with `H.betaNext`. -/
@[simp, grind =] theorem stabilize_betaNext_some (r₀ : Region) (p : Point) :
    (stabilize H r₀).betaNext (some p) = some (H.betaNext p) := rfl

/-- The stabilized `β`-arc predecessor fixes the new self-crossing `none`. -/
@[simp, grind =] theorem stabilize_betaNext_symm_none (r₀ : Region) :
    (stabilize H r₀).betaNext.symm none = none := rfl

/-- On original crossings `some p`, the stabilized `β`-arc predecessor agrees with
`H.betaNext.symm`. -/
@[simp, grind =] theorem stabilize_betaNext_symm_some (r₀ : Region) (p : Point) :
    (stabilize H r₀).betaNext.symm (some p) = some (H.betaNext.symm p) := rfl

/-- The left `α`-side region of the stabilized self-crossing `none` is `r₀`. -/
@[simp, grind =] theorem stabilize_alphaLeft_none (r₀ : Region) :
    (stabilize H r₀).alphaLeft none = r₀ := rfl

/-- On original crossings `some p`, `alphaLeft` in `stabilize H r₀` agrees with `H.alphaLeft`. -/
@[simp, grind =] theorem stabilize_alphaLeft_some (r₀ : Region) (p : Point) :
    (stabilize H r₀).alphaLeft (some p) = H.alphaLeft p := rfl

/-- The right `α`-side region of the stabilized self-crossing `none` is `r₀`. -/
@[simp, grind =] theorem stabilize_alphaRight_none (r₀ : Region) :
    (stabilize H r₀).alphaRight none = r₀ := rfl

/-- On original crossings `some p`, `alphaRight` in `stabilize H r₀` agrees with `H.alphaRight`.
-/
@[simp, grind =] theorem stabilize_alphaRight_some (r₀ : Region) (p : Point) :
    (stabilize H r₀).alphaRight (some p) = H.alphaRight p := rfl

/-- The left `β`-side region of the stabilized self-crossing `none` is `r₀`. -/
@[simp, grind =] theorem stabilize_betaLeft_none (r₀ : Region) :
    (stabilize H r₀).betaLeft none = r₀ := rfl

/-- On original crossings `some p`, `betaLeft` in `stabilize H r₀` agrees with `H.betaLeft`. -/
@[simp, grind =] theorem stabilize_betaLeft_some (r₀ : Region) (p : Point) :
    (stabilize H r₀).betaLeft (some p) = H.betaLeft p := rfl

/-- The right `β`-side region of the stabilized self-crossing `none` is `r₀`. -/
@[simp, grind =] theorem stabilize_betaRight_none (r₀ : Region) :
    (stabilize H r₀).betaRight none = r₀ := rfl

/-- On original crossings `some p`, `betaRight` in `stabilize H r₀` agrees with `H.betaRight`. -/
@[simp, grind =] theorem stabilize_betaRight_some (r₀ : Region) (p : Point) :
    (stabilize H r₀).betaRight (some p) = H.betaRight p := rfl

/-- Stabilization leaves the basepoint map unchanged. -/
@[simp, grind =] theorem stabilize_basepoint (r₀ : Region) (z : Basepoint) :
    (stabilize H r₀).basepoint z = H.basepoint z := rfl

/-- Region Euler-characteristic update under index-one punctured-torus stabilization of `H` at
`r₀`: forming a connected sum with a punctured torus inside `r₀` decreases `χ r₀` by `1` and leaves
all other region Euler characteristics unchanged. -/
def stabilizeChi (_H : HeegaardRegionSystem n Point Region Basepoint) [DecidableEq Region]
    (χ : Region → ℤ) (r₀ : Region) : Region → ℤ :=
  Function.update χ r₀ (χ r₀ - 1)

/-- Defining formula for `HeegaardRegionSystem.stabilizeChi`. -/
theorem stabilizeChi_def [DecidableEq Region] (χ : Region → ℤ) (r₀ : Region) :
    stabilizeChi H χ r₀ = Function.update χ r₀ (χ r₀ - 1) := rfl

/-- At the stabilization region `r₀`, `stabilizeChi` decreases `χ r₀` by `1`. -/
@[simp, grind =] theorem stabilizeChi_self [DecidableEq Region] (χ : Region → ℤ) (r₀ : Region) :
    stabilizeChi H χ r₀ r₀ = χ r₀ - 1 := by simp [stabilizeChi_def]

/-- Away from the stabilization region `r₀`, `stabilizeChi` agrees with `χ`. -/
@[simp, grind =] theorem stabilizeChi_of_ne [DecidableEq Region] (χ : Region → ℤ)
    {r₀ r : Region} (hne : r ≠ r₀) : stabilizeChi H χ r₀ r = χ r := by
  simp [stabilizeChi_def, hne]

/-- Total region Euler characteristic decreases by `1` under `stabilizeChi`. -/
theorem sum_stabilizeChi [DecidableEq Region] [Fintype Region] (χ : Region → ℤ) (r₀ : Region) :
    ∑ r, stabilizeChi H χ r₀ r = (∑ r, χ r) - 1 := by
  have h1 := Finset.add_sum_erase Finset.univ (stabilizeChi H χ r₀) (Finset.mem_univ r₀)
  have h2 := Finset.add_sum_erase Finset.univ χ (Finset.mem_univ r₀)
  have herase : ∑ r ∈ Finset.univ.erase r₀, stabilizeChi H χ r₀ r =
      ∑ r ∈ Finset.univ.erase r₀, χ r :=
    Finset.sum_congr rfl fun r hr ↦ stabilizeChi_of_ne H χ (Finset.ne_of_mem_erase hr)
  rw [stabilizeChi_self, herase] at h1
  omega

/-- Index-one stabilization shifts the surface Euler quantity `∑ r, χ r - #(α ∩ β)` by `-2`,
decrementing `∑ r, χ r` by `1` and incrementing `#(α ∩ β)` by `1`. -/
theorem sum_stabilizeChi_sub_card [Fintype Point] [DecidableEq Region] [Fintype Region]
    (χ : Region → ℤ) (r₀ : Region) :
    ∑ r, stabilizeChi H χ r₀ r - (Fintype.card (Option Point) : ℤ) =
      (∑ r, χ r - Fintype.card Point) - 2 := by
  rw [sum_stabilizeChi H χ r₀, Fintype.card_option]; push_cast; omega

/-- Stabilization preserves the closed-surface genus-`n` Euler normalization
`∑ r, χ r - #(α ∩ β) = 2 - 2n` (shifting `n` to `n + 1`). -/
theorem sum_stabilizeChi_sub_card_eq_two_sub_two_mul [Fintype Point] [DecidableEq Region]
    [Fintype Region] {χ : Region → ℤ} (r₀ : Region)
    (hχ : ∑ r, χ r - Fintype.card Point = 2 - 2 * (n : ℤ)) :
    ∑ r, stabilizeChi H χ r₀ r - (Fintype.card (Option Point) : ℤ) =
      2 - 2 * ((n + 1 : ℕ) : ℤ) := by
  rw [sum_stabilizeChi_sub_card H χ r₀, hχ]; push_cast; omega

end StabilizeDef

end HeegaardRegionSystem

namespace TauCeti.HeegaardIntersectionSystem

section CompatShims

variable {n : ℕ} {Point : Type*} (D : HeegaardIntersectionSystem n Point)

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.stabilize]
abbrev stabilize : HeegaardIntersectionSystem (n + 1) (Option Point) :=
  _root_.HeegaardIntersectionSystem.stabilize D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.stabilize_def]
theorem stabilize_def :
    D.stabilize =
      { pointFintype := @instFintypeOption Point D.pointFintype
        alpha := Option.elim' (Fin.last n) (fun p ↦ (D.alpha p).castSucc)
        beta := Option.elim' (Fin.last n) (fun p ↦ (D.beta p).castSucc) } :=
  _root_.HeegaardIntersectionSystem.stabilize_def D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.stabilize_alpha_none]
theorem stabilize_alpha_none : D.stabilize.alpha none = Fin.last n :=
  _root_.HeegaardIntersectionSystem.stabilize_alpha_none D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.stabilize_alpha_some]
theorem stabilize_alpha_some (p : Point) :
    D.stabilize.alpha (some p) = (D.alpha p).castSucc :=
  _root_.HeegaardIntersectionSystem.stabilize_alpha_some D p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.stabilize_beta_none]
theorem stabilize_beta_none : D.stabilize.beta none = Fin.last n :=
  _root_.HeegaardIntersectionSystem.stabilize_beta_none D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.stabilize_beta_some]
theorem stabilize_beta_some (p : Point) :
    D.stabilize.beta (some p) = (D.beta p).castSucc :=
  _root_.HeegaardIntersectionSystem.stabilize_beta_some D p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.val_stabilize_last]
theorem val_stabilize_last (g : D.stabilize.Generator) :
    (g.2 (Fin.last n) : Option Point) = none :=
  _root_.HeegaardIntersectionSystem.val_stabilize_last D g

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.point_stabilize_last]
theorem point_stabilize_last (g : D.stabilize.Generator) :
    D.stabilize.point g (Fin.last n) = none :=
  _root_.HeegaardIntersectionSystem.point_stabilize_last D g

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.fst_stabilize_last]
theorem fst_stabilize_last (g : D.stabilize.Generator) :
    g.1 (Fin.last n) = Fin.last n :=
  _root_.HeegaardIntersectionSystem.fst_stabilize_last D g

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.unstabilizePoint]
abbrev unstabilizePoint (g : D.stabilize.Generator) (i : Fin n) : Point :=
  _root_.HeegaardIntersectionSystem.unstabilizePoint D g i

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.some_unstabilizePoint]
theorem some_unstabilizePoint (g : D.stabilize.Generator) (i : Fin n) :
    some (D.unstabilizePoint g i) = (g.2 i.castSucc : Option Point) :=
  _root_.HeegaardIntersectionSystem.some_unstabilizePoint D g i

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.alpha_unstabilizePoint]
theorem alpha_unstabilizePoint (g : D.stabilize.Generator) (i : Fin n) :
    D.alpha (D.unstabilizePoint g i) = i :=
  _root_.HeegaardIntersectionSystem.alpha_unstabilizePoint D g i

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.unstabilizePerm]
abbrev unstabilizePerm (σ : Equiv.Perm (Fin (n + 1))) (hlast : σ (Fin.last n) = Fin.last n) :
    Equiv.Perm (Fin n) :=
  _root_.HeegaardIntersectionSystem.unstabilizePerm σ hlast

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.castSucc_unstabilizePerm]
theorem castSucc_unstabilizePerm (σ : Equiv.Perm (Fin (n + 1)))
    (hlast : σ (Fin.last n) = Fin.last n) (i : Fin n) :
    (unstabilizePerm σ hlast i).castSucc = σ i.castSucc :=
  _root_.HeegaardIntersectionSystem.castSucc_unstabilizePerm σ hlast i

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.unstabilizeGenerator]
abbrev unstabilizeGenerator (g : D.stabilize.Generator) : D.Generator :=
  _root_.HeegaardIntersectionSystem.unstabilizeGenerator D g

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.stabilizeGenerator]
abbrev stabilizeGenerator (x : D.Generator) : D.stabilize.Generator :=
  _root_.HeegaardIntersectionSystem.stabilizeGenerator D x

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.stabilizeGeneratorEquiv]
abbrev stabilizeGeneratorEquiv : D.stabilize.Generator ≃ D.Generator :=
  _root_.HeegaardIntersectionSystem.stabilizeGeneratorEquiv D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.stabilizeGeneratorEquiv_apply]
theorem stabilizeGeneratorEquiv_apply (g : D.stabilize.Generator) :
    D.stabilizeGeneratorEquiv g = D.unstabilizeGenerator g :=
  _root_.HeegaardIntersectionSystem.stabilizeGeneratorEquiv_apply D g

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.stabilizeGeneratorEquiv_symm_apply]
theorem stabilizeGeneratorEquiv_symm_apply (x : D.Generator) :
    D.stabilizeGeneratorEquiv.symm x = D.stabilizeGenerator x :=
  _root_.HeegaardIntersectionSystem.stabilizeGeneratorEquiv_symm_apply D x

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.val_stabilizeGeneratorEquiv_apply]
theorem val_stabilizeGeneratorEquiv_apply (g : D.stabilize.Generator) (i : Fin n) :
    ((D.stabilizeGeneratorEquiv g).2 i : Point) = D.unstabilizePoint g i :=
  _root_.HeegaardIntersectionSystem.val_stabilizeGeneratorEquiv_apply D g i

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.val_stabilizeGeneratorEquiv_symm_castSucc]
theorem val_stabilizeGeneratorEquiv_symm_castSucc (x : D.Generator) (i : Fin n) :
    ((D.stabilizeGeneratorEquiv.symm x).2 i.castSucc : Option Point) = some (x.2 i : Point) :=
  _root_.HeegaardIntersectionSystem.val_stabilizeGeneratorEquiv_symm_castSucc D x i

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.point_stabilizeGeneratorEquiv_symm_castSucc]
theorem point_stabilizeGeneratorEquiv_symm_castSucc (x : D.Generator) (i : Fin n) :
    D.stabilize.point (D.stabilizeGeneratorEquiv.symm x) i.castSucc = some (D.point x i) :=
  _root_.HeegaardIntersectionSystem.point_stabilizeGeneratorEquiv_symm_castSucc D x i

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.point_stabilizeGeneratorEquiv_symm_last]
theorem point_stabilizeGeneratorEquiv_symm_last (x : D.Generator) :
    D.stabilize.point (D.stabilizeGeneratorEquiv.symm x) (Fin.last n) = none :=
  _root_.HeegaardIntersectionSystem.point_stabilizeGeneratorEquiv_symm_last D x

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.card_generator_stabilize]
theorem card_generator_stabilize :
    Fintype.card D.stabilize.Generator = Fintype.card D.Generator :=
  _root_.HeegaardIntersectionSystem.card_generator_stabilize D

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.generatorChain_stabilizeGeneratorEquiv_symm]
theorem generatorChain_stabilizeGeneratorEquiv_symm (x : D.Generator) :
    D.stabilize.generatorChain (D.stabilizeGeneratorEquiv.symm x) =
      Option.elim' 1 (D.generatorChain x) :=
  _root_.HeegaardIntersectionSystem.generatorChain_stabilizeGeneratorEquiv_symm D x

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.generatorChain_stabilizeGeneratorEquiv_symm_none]
theorem generatorChain_stabilizeGeneratorEquiv_symm_none (x : D.Generator) :
    D.stabilize.generatorChain (D.stabilizeGeneratorEquiv.symm x) none = 1 :=
  _root_.HeegaardIntersectionSystem.generatorChain_stabilizeGeneratorEquiv_symm_none D x

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardIntersectionSystem.generatorChain_stabilizeGeneratorEquiv_symm_some]
theorem generatorChain_stabilizeGeneratorEquiv_symm_some (x : D.Generator) (p : Point) :
    D.stabilize.generatorChain (D.stabilizeGeneratorEquiv.symm x) (some p) =
      D.generatorChain x p :=
  _root_.HeegaardIntersectionSystem.generatorChain_stabilizeGeneratorEquiv_symm_some D x p

end CompatShims

end TauCeti.HeegaardIntersectionSystem

namespace TauCeti.HeegaardRegionSystem

section CompatShims

variable {n : ℕ} {Point : Type*} {Region : Type*} {Basepoint : Type*}
  (H : HeegaardRegionSystem n Point Region Basepoint)

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.optionCongr_isCycleOn_stabilize]
theorem optionCongr_isCycleOn_stabilize {σ : Equiv.Perm Point} {f : Point → Fin n}
    (hσ : ∀ i : Fin n, σ.IsCycleOn {p | f p = i}) (k : Fin (n + 1)) :
    Equiv.Perm.IsCycleOn σ.optionCongr
      {q : Option Point | Option.elim' (Fin.last n) (fun p ↦ (f p).castSucc) q = k} :=
  _root_.HeegaardRegionSystem.optionCongr_isCycleOn_stabilize hσ k

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize]
abbrev stabilize (r₀ : Region) : HeegaardRegionSystem (n + 1) (Option Point) Region Basepoint :=
  _root_.HeegaardRegionSystem.stabilize H r₀

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.toHeegaardIntersectionSystem_stabilize]
theorem toHeegaardIntersectionSystem_stabilize (r₀ : Region) :
    (H.stabilize r₀).toHeegaardIntersectionSystem = H.toHeegaardIntersectionSystem.stabilize :=
  _root_.HeegaardRegionSystem.toHeegaardIntersectionSystem_stabilize H r₀

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilizeGeneratorEquiv]
abbrev stabilizeGeneratorEquiv (r₀ : Region) : (H.stabilize r₀).Generator ≃ H.Generator :=
  _root_.HeegaardRegionSystem.stabilizeGeneratorEquiv H r₀

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_alphaNext_none]
theorem stabilize_alphaNext_none (r₀ : Region) :
    (H.stabilize r₀).alphaNext none = none :=
  _root_.HeegaardRegionSystem.stabilize_alphaNext_none H r₀

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_alphaNext_some]
theorem stabilize_alphaNext_some (r₀ : Region) (p : Point) :
    (H.stabilize r₀).alphaNext (some p) = some (H.alphaNext p) :=
  _root_.HeegaardRegionSystem.stabilize_alphaNext_some H r₀ p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_alphaNext_symm_none]
theorem stabilize_alphaNext_symm_none (r₀ : Region) :
    (H.stabilize r₀).alphaNext.symm none = none :=
  _root_.HeegaardRegionSystem.stabilize_alphaNext_symm_none H r₀

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_alphaNext_symm_some]
theorem stabilize_alphaNext_symm_some (r₀ : Region) (p : Point) :
    (H.stabilize r₀).alphaNext.symm (some p) = some (H.alphaNext.symm p) :=
  _root_.HeegaardRegionSystem.stabilize_alphaNext_symm_some H r₀ p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_betaNext_none]
theorem stabilize_betaNext_none (r₀ : Region) :
    (H.stabilize r₀).betaNext none = none :=
  _root_.HeegaardRegionSystem.stabilize_betaNext_none H r₀

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_betaNext_some]
theorem stabilize_betaNext_some (r₀ : Region) (p : Point) :
    (H.stabilize r₀).betaNext (some p) = some (H.betaNext p) :=
  _root_.HeegaardRegionSystem.stabilize_betaNext_some H r₀ p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_betaNext_symm_none]
theorem stabilize_betaNext_symm_none (r₀ : Region) :
    (H.stabilize r₀).betaNext.symm none = none :=
  _root_.HeegaardRegionSystem.stabilize_betaNext_symm_none H r₀

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_betaNext_symm_some]
theorem stabilize_betaNext_symm_some (r₀ : Region) (p : Point) :
    (H.stabilize r₀).betaNext.symm (some p) = some (H.betaNext.symm p) :=
  _root_.HeegaardRegionSystem.stabilize_betaNext_symm_some H r₀ p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_alphaLeft_none]
theorem stabilize_alphaLeft_none (r₀ : Region) :
    (H.stabilize r₀).alphaLeft none = r₀ :=
  _root_.HeegaardRegionSystem.stabilize_alphaLeft_none H r₀

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_alphaLeft_some]
theorem stabilize_alphaLeft_some (r₀ : Region) (p : Point) :
    (H.stabilize r₀).alphaLeft (some p) = H.alphaLeft p :=
  _root_.HeegaardRegionSystem.stabilize_alphaLeft_some H r₀ p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_alphaRight_none]
theorem stabilize_alphaRight_none (r₀ : Region) :
    (H.stabilize r₀).alphaRight none = r₀ :=
  _root_.HeegaardRegionSystem.stabilize_alphaRight_none H r₀

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_alphaRight_some]
theorem stabilize_alphaRight_some (r₀ : Region) (p : Point) :
    (H.stabilize r₀).alphaRight (some p) = H.alphaRight p :=
  _root_.HeegaardRegionSystem.stabilize_alphaRight_some H r₀ p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_betaLeft_none]
theorem stabilize_betaLeft_none (r₀ : Region) :
    (H.stabilize r₀).betaLeft none = r₀ :=
  _root_.HeegaardRegionSystem.stabilize_betaLeft_none H r₀

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_betaLeft_some]
theorem stabilize_betaLeft_some (r₀ : Region) (p : Point) :
    (H.stabilize r₀).betaLeft (some p) = H.betaLeft p :=
  _root_.HeegaardRegionSystem.stabilize_betaLeft_some H r₀ p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_betaRight_none]
theorem stabilize_betaRight_none (r₀ : Region) :
    (H.stabilize r₀).betaRight none = r₀ :=
  _root_.HeegaardRegionSystem.stabilize_betaRight_none H r₀

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_betaRight_some]
theorem stabilize_betaRight_some (r₀ : Region) (p : Point) :
    (H.stabilize r₀).betaRight (some p) = H.betaRight p :=
  _root_.HeegaardRegionSystem.stabilize_betaRight_some H r₀ p

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilize_basepoint]
theorem stabilize_basepoint (r₀ : Region) (z : Basepoint) :
    (H.stabilize r₀).basepoint z = H.basepoint z :=
  _root_.HeegaardRegionSystem.stabilize_basepoint H r₀ z

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilizeChi]
abbrev stabilizeChi (_H : HeegaardRegionSystem n Point Region Basepoint) [DecidableEq Region]
    (χ : Region → ℤ) (r₀ : Region) : Region → ℤ :=
  _root_.HeegaardRegionSystem.stabilizeChi _H χ r₀

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilizeChi_def]
theorem stabilizeChi_def [DecidableEq Region] (χ : Region → ℤ) (r₀ : Region) :
    H.stabilizeChi χ r₀ = Function.update χ r₀ (χ r₀ - 1) :=
  _root_.HeegaardRegionSystem.stabilizeChi_def H χ r₀

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilizeChi_self]
theorem stabilizeChi_self [DecidableEq Region] (χ : Region → ℤ) (r₀ : Region) :
    H.stabilizeChi χ r₀ r₀ = χ r₀ - 1 :=
  _root_.HeegaardRegionSystem.stabilizeChi_self H χ r₀

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.stabilizeChi_of_ne]
theorem stabilizeChi_of_ne [DecidableEq Region] (χ : Region → ℤ)
    {r₀ r : Region} (hne : r ≠ r₀) : H.stabilizeChi χ r₀ r = χ r :=
  _root_.HeegaardRegionSystem.stabilizeChi_of_ne H χ hne

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.sum_stabilizeChi]
theorem sum_stabilizeChi [DecidableEq Region] [Fintype Region] (χ : Region → ℤ) (r₀ : Region) :
    ∑ r, H.stabilizeChi χ r₀ r = (∑ r, χ r) - 1 :=
  _root_.HeegaardRegionSystem.sum_stabilizeChi H χ r₀

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.sum_stabilizeChi_sub_card]
theorem sum_stabilizeChi_sub_card [Fintype Point] [DecidableEq Region] [Fintype Region]
    (χ : Region → ℤ) (r₀ : Region) :
    ∑ r, H.stabilizeChi χ r₀ r - (Fintype.card (Option Point) : ℤ) =
      (∑ r, χ r - Fintype.card Point) - 2 :=
  _root_.HeegaardRegionSystem.sum_stabilizeChi_sub_card H χ r₀

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
@[inherit_doc _root_.HeegaardRegionSystem.sum_stabilizeChi_sub_card_eq_two_sub_two_mul]
theorem sum_stabilizeChi_sub_card_eq_two_sub_two_mul [Fintype Point] [DecidableEq Region]
    [Fintype Region] {χ : Region → ℤ} (r₀ : Region)
    (hχ : ∑ r, χ r - Fintype.card Point = 2 - 2 * (n : ℤ)) :
    ∑ r, H.stabilizeChi χ r₀ r - (Fintype.card (Option Point) : ℤ) =
      2 - 2 * ((n + 1 : ℕ) : ℤ) :=
  _root_.HeegaardRegionSystem.sum_stabilizeChi_sub_card_eq_two_sub_two_mul H r₀ hχ

end CompatShims

end TauCeti.HeegaardRegionSystem
