module

public import PaperLib.Algebra.YangBaxter.StructureMonoid
public import PaperLib.GroupTheory.Monoid.Rewriting.SignedMonoid
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Basic

/-!
# Structure Groups and Lu--Yan--Zhu Braided Group Extensions

This module formalizes the structure group $G(X, r)$ of a set-theoretic Yang--Baxter map
$r : X \times X \to X \times X$, its signed monoid rewriting presentation via `signedYBESol` on
`X × Bool`, and Lu--Yan--Zhu's theorem equipping $G(X, r)$ with a unique braiding $\bar{r}$
extending $r$ whenever $r$ is a bijective left-right non-degenerate Yang--Baxter solution.

## Main declarations

* `YangBaxter.signedYBESol`, `YangBaxter.bijective_signedYBESol`,
  `YangBaxter.isYBESolution_signedYBESol`: Lu--Yan--Zhu's bijective Yang--Baxter extension of $r$
  to the signed alphabet `X × Bool`.
* `YangBaxter.signedStructureRel`, `YangBaxter.structureGroupEquivPresentedMonoid`: equivalence
  between $G(X, r)$ (`YangBaxter.StructureGroup r` from
  `PaperLib.Algebra.LeftBrace.StructureGroup`) and the signed monoid presentation combining
  free-group cancellation with positive structure relations.
* `YangBaxter.structureGroupR`, `YangBaxter.structureGroupR_of`,
  `YangBaxter.isBraiding_structureGroupR`, `YangBaxter.structureGroupR_unique`: construction and
  uniqueness of the Lu--Yan--Zhu braiding $\bar{r}$ on $G(X, r)$.
* `YangBaxter.exists_nontrivial_structureGroup_not_injective_of`: `Fin 2` witness showing
  $G(X, r)$ can be nontrivial while `StructureGroup.of r` fails injectivity.
-/

public section

namespace YangBaxter

/-! ### Section 1: Signed Yang--Baxter Extension on $X \times \mathrm{Bool}$ -/

section SignedYBESol

variable {X : Type*}

/-- Lu--Yan--Zhu extension of a bijective left-right non-degenerate map $r : X \times X \to
X \times X$ to the signed alphabet `X × Bool`, with positive generators `(x, true)` and formal
inverses `(x, false)`. -/
noncomputable def signedYBESol {r : X × X → X × X}
    (hL : ∀ x : X, Function.Bijective (ybeLeft r x))
    (hR : ∀ y : X, Function.Bijective (ybeRight r y)) (hb : Function.Bijective r) :
    (X × Bool) × (X × Bool) → (X × Bool) × (X × Bool)
  | ((a, true), (b, true)) =>
      let p := r (a, b)
      ((p.1, true), (p.2, true))
  | ((a, false), (b, true)) =>
      let c := (Equiv.ofBijective _ (hL a)).symm b
      let d := ybeRight r c a
      ((c, true), (d, false))
  | ((a, true), (b, false)) =>
      let d := (Equiv.ofBijective _ (hR b)).symm a
      let c := ybeLeft r d b
      ((c, false), (d, true))
  | ((a, false), (b, false)) =>
      let p := (Equiv.ofBijective _ hb).symm (b, a)
      ((p.2, false), (p.1, false))

@[simp]
theorem signedYBESol_tt {r : X × X → X × X}
    (hL : ∀ x : X, Function.Bijective (ybeLeft r x))
    (hR : ∀ y : X, Function.Bijective (ybeRight r y)) (hb : Function.Bijective r) (a b : X) :
    signedYBESol hL hR hb ((a, true), (b, true)) =
      ((ybeLeft r a b, true), (ybeRight r b a, true)) := by
  rfl

/-- Characterization of `signedYBESol` on `(true, true)` inputs. -/
theorem signedYBESol_tt_eq_iff {r : X × X → X × X}
    (hL : ∀ x : X, Function.Bijective (ybeLeft r x))
    (hR : ∀ y : X, Function.Bijective (ybeRight r y)) (hb : Function.Bijective r)
    (a b c d : X) :
    signedYBESol hL hR hb ((a, true), (b, true)) = ((c, true), (d, true)) ↔
      r (a, b) = (c, d) := by
  simp only [signedYBESol_tt, Prod.mk.injEq, and_true]
  exact ⟨fun h ↦ Prod.ext h.1 h.2, fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-- Characterization of `signedYBESol` on `(false, true)` inputs. -/
theorem signedYBESol_ft_eq_iff {r : X × X → X × X}
    (hL : ∀ x : X, Function.Bijective (ybeLeft r x))
    (hR : ∀ y : X, Function.Bijective (ybeRight r y)) (hb : Function.Bijective r)
    (a b c d : X) :
    signedYBESol hL hR hb ((a, false), (b, true)) = ((c, true), (d, false)) ↔
      r (a, c) = (b, d) := by
  dsimp only [signedYBESol]
  simp only [Prod.mk.injEq, and_true]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact Prod.ext ((Equiv.ofBijective _ (hL a)).apply_symm_apply b) rfl
  · intro h
    have hc : (Equiv.ofBijective _ (hL a)).symm b = c :=
      (Equiv.ofBijective _ (hL a)).symm_apply_eq.mpr (congrArg Prod.fst h).symm
    refine ⟨hc, ?_⟩
    rw [hc]
    exact congrArg Prod.snd h

/-- Characterization of `signedYBESol` on `(true, false)` inputs. -/
theorem signedYBESol_tf_eq_iff {r : X × X → X × X}
    (hL : ∀ x : X, Function.Bijective (ybeLeft r x))
    (hR : ∀ y : X, Function.Bijective (ybeRight r y)) (hb : Function.Bijective r)
    (a b c d : X) :
    signedYBESol hL hR hb ((a, true), (b, false)) = ((c, false), (d, true)) ↔
      r (d, b) = (c, a) := by
  dsimp only [signedYBESol]
  simp only [Prod.mk.injEq, and_true]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact Prod.ext rfl ((Equiv.ofBijective _ (hR b)).apply_symm_apply a)
  · intro h
    have hd : (Equiv.ofBijective _ (hR b)).symm a = d :=
      (Equiv.ofBijective _ (hR b)).symm_apply_eq.mpr (congrArg Prod.snd h).symm
    refine ⟨?_, hd⟩
    rw [hd]
    exact congrArg Prod.fst h

/-- Characterization of `signedYBESol` on `(false, false)` inputs. -/
theorem signedYBESol_ff_eq_iff {r : X × X → X × X}
    (hL : ∀ x : X, Function.Bijective (ybeLeft r x))
    (hR : ∀ y : X, Function.Bijective (ybeRight r y)) (hb : Function.Bijective r)
    (a b c d : X) :
    signedYBESol hL hR hb ((a, false), (b, false)) = ((c, false), (d, false)) ↔
      r (d, c) = (b, a) := by
  dsimp only [signedYBESol]
  simp only [Prod.mk.injEq, and_true]
  constructor
  · rintro ⟨h1, h2⟩
    have hp : (Equiv.ofBijective _ hb).symm (b, a) = (d, c) := Prod.ext h2 h1
    exact (Equiv.ofBijective _ hb).symm_apply_eq.mp hp |>.symm
  · intro h
    have hp : (Equiv.ofBijective _ hb).symm (b, a) = (d, c) :=
      (Equiv.ofBijective _ hb).symm_apply_eq.mpr h.symm
    exact ⟨congrArg Prod.snd hp, congrArg Prod.fst hp⟩

private theorem signedYBESol_ft_exists {r : X × X → X × X}
    (hL : ∀ x : X, Function.Bijective (ybeLeft r x))
    (hR : ∀ y : X, Function.Bijective (ybeRight r y)) (hb : Function.Bijective r) (a b : X) :
    ∃ c d : X, signedYBESol hL hR hb ((a, false), (b, true)) = ((c, true), (d, false)) ∧
      r (a, c) = (b, d) := by
  let p := signedYBESol hL hR hb ((a, false), (b, true))
  have h : p = ((p.1.1, true), (p.2.1, false)) := rfl
  exact ⟨p.1.1, p.2.1, h, (signedYBESol_ft_eq_iff hL hR hb a b _ _).mp h⟩

private theorem signedYBESol_tf_exists {r : X × X → X × X}
    (hL : ∀ x : X, Function.Bijective (ybeLeft r x))
    (hR : ∀ y : X, Function.Bijective (ybeRight r y)) (hb : Function.Bijective r) (a b : X) :
    ∃ c d : X, signedYBESol hL hR hb ((a, true), (b, false)) = ((c, false), (d, true)) ∧
      r (d, b) = (c, a) := by
  let p := signedYBESol hL hR hb ((a, true), (b, false))
  have h : p = ((p.1.1, false), (p.2.1, true)) := rfl
  exact ⟨p.1.1, p.2.1, h, (signedYBESol_tf_eq_iff hL hR hb a b _ _).mp h⟩

private theorem signedYBESol_ff_exists {r : X × X → X × X}
    (hL : ∀ x : X, Function.Bijective (ybeLeft r x))
    (hR : ∀ y : X, Function.Bijective (ybeRight r y)) (hb : Function.Bijective r) (a b : X) :
    ∃ c d : X, signedYBESol hL hR hb ((a, false), (b, false)) = ((c, false), (d, false)) ∧
      r (d, c) = (b, a) := by
  let p := signedYBESol hL hR hb ((a, false), (b, false))
  have h : p = ((p.1.1, false), (p.2.1, false)) := rfl
  exact ⟨p.1.1, p.2.1, h, (signedYBESol_ff_eq_iff hL hR hb a b _ _).mp h⟩

/-- The signed map `signedYBESol hL hR hb` on `(X × Bool) × (X × Bool)` is bijective. -/
theorem bijective_signedYBESol {r : X × X → X × X}
    (hL : ∀ x : X, Function.Bijective (ybeLeft r x))
    (hR : ∀ y : X, Function.Bijective (ybeRight r y)) (hb : Function.Bijective r) :
    Function.Bijective (signedYBESol hL hR hb) := by
  let inv : (X × Bool) × (X × Bool) → (X × Bool) × (X × Bool)
    | ((c, true), (d, true)) =>
        let p := (Equiv.ofBijective _ hb).symm (c, d)
        ((p.1, true), (p.2, true))
    | ((c, true), (d, false)) =>
        let a := (Equiv.ofBijective _ (hR c)).symm d
        let b := ybeLeft r a c
        ((a, false), (b, true))
    | ((c, false), (d, true)) =>
        let b := (Equiv.ofBijective _ (hL d)).symm c
        let a := ybeRight r b d
        ((a, true), (b, false))
    | ((c, false), (d, false)) =>
        let p := r (d, c)
        ((p.2, false), (p.1, false))
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · rintro ⟨⟨a, ea⟩, ⟨b, eb⟩⟩
    cases ea <;> cases eb
    · dsimp only [signedYBESol, inv]
      exact congrArg (fun q ↦ ((q.2, false), (q.1, false)))
        ((Equiv.ofBijective _ hb).apply_symm_apply (b, a))
    · dsimp only [signedYBESol, inv]
      have h2 : (Equiv.ofBijective _ (hR ((Equiv.ofBijective _ (hL a)).symm b))).symm
          (ybeRight r ((Equiv.ofBijective _ (hL a)).symm b) a) = a :=
        (Equiv.ofBijective _ (hR _)).symm_apply_apply a
      rw [h2]
      exact Prod.ext rfl (Prod.ext ((Equiv.ofBijective _ (hL a)).apply_symm_apply b) rfl)
    · dsimp only [signedYBESol, inv]
      have h1 : (Equiv.ofBijective _ (hL ((Equiv.ofBijective _ (hR b)).symm a))).symm
          (ybeLeft r ((Equiv.ofBijective _ (hR b)).symm a) b) = b :=
        (Equiv.ofBijective _ (hL _)).symm_apply_apply b
      rw [h1]
      exact Prod.ext (Prod.ext ((Equiv.ofBijective _ (hR b)).apply_symm_apply a) rfl) rfl
    · dsimp only [signedYBESol, inv]
      exact congrArg (fun q ↦ ((q.1, true), (q.2, true)))
        ((Equiv.ofBijective _ hb).symm_apply_apply (a, b))
  · rintro ⟨⟨c, ec⟩, ⟨d, ed⟩⟩
    cases ec <;> cases ed
    · dsimp only [inv, signedYBESol]
      exact congrArg (fun q ↦ ((q.2, false), (q.1, false)))
        ((Equiv.ofBijective _ hb).symm_apply_apply (d, c))
    · dsimp only [inv, signedYBESol]
      have h1 : (Equiv.ofBijective _ (hR ((Equiv.ofBijective _ (hL d)).symm c))).symm
          (ybeRight r ((Equiv.ofBijective _ (hL d)).symm c) d) = d :=
        (Equiv.ofBijective _ (hR _)).symm_apply_apply d
      rw [h1]
      exact Prod.ext (Prod.ext ((Equiv.ofBijective _ (hL d)).apply_symm_apply c) rfl) rfl
    · dsimp only [inv, signedYBESol]
      have h1 : (Equiv.ofBijective _ (hL ((Equiv.ofBijective _ (hR c)).symm d))).symm
          (ybeLeft r ((Equiv.ofBijective _ (hR c)).symm d) c) = c :=
        (Equiv.ofBijective _ (hL _)).symm_apply_apply c
      rw [h1]
      exact Prod.ext rfl (Prod.ext ((Equiv.ofBijective _ (hR c)).apply_symm_apply d) rfl)
    · dsimp only [inv, signedYBESol]
      exact congrArg (fun q ↦ ((q.1, true), (q.2, true)))
        ((Equiv.ofBijective _ hb).apply_symm_apply (c, d))

/-- The signed map `signedYBESol` satisfies the set-theoretic Yang--Baxter equation on
`X × Bool` whenever `r` is a bijective non-degenerate Yang--Baxter solution. -/
theorem isYBESolution_signedYBESol {r : X × X → X × X} (hr : IsNondegenerateYBESolution r)
    (hb : Function.Bijective r) :
    IsYBESolution (signedYBESol hr.2.1 hr.2.2 hb) := by
  have hybe : ∀ x y z : X,
      map12 r (map23 r (map12 r (x, y, z))) = map23 r (map12 r (map23 r (x, y, z))) :=
    (isYBESolution_iff_forall r).mp hr.1
  let R := signedYBESol hr.2.1 hr.2.2 hb
  have hinj12 : Function.Injective (map12 r) := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    simp only [map12_apply, Prod.mk.injEq] at h
    have hp := Prod.mk.inj (hb.1 (Prod.ext h.1 h.2.1))
    exact Prod.ext hp.1 (Prod.ext hp.2 h.2.2)
  have hinj23 : Function.Injective (map23 r) := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    simp only [map23_apply, Prod.mk.injEq] at h
    have hp := Prod.mk.inj (hb.1 (Prod.ext h.2.1 h.2.2))
    exact Prod.ext h.1 (Prod.ext hp.1 hp.2)
  rw [isYBESolution_iff_forall]
  rintro ⟨a, ea⟩ ⟨b, eb⟩ ⟨c, ec⟩
  cases ea <;> cases eb <;> cases ec
  · -- (-, -, -)
    obtain ⟨p, q, e1, hL1⟩ := signedYBESol_ff_exists hr.2.1 hr.2.2 hb a b
    obtain ⟨s, t, e2, hL2⟩ := signedYBESol_ff_exists hr.2.1 hr.2.2 hb q c
    obtain ⟨u, v, e3, hL3⟩ := signedYBESol_ff_exists hr.2.1 hr.2.2 hb p s
    obtain ⟨b', c', f1, hR1⟩ := signedYBESol_ff_exists hr.2.1 hr.2.2 hb b c
    obtain ⟨u', q', f2, hR2⟩ := signedYBESol_ff_exists hr.2.1 hr.2.2 hb a b'
    obtain ⟨v', t', f3, hR3⟩ := signedYBESol_ff_exists hr.2.1 hr.2.2 hb q' c'
    have hLHS : map23 r (map12 r (map23 r (t, v, u))) = (c, b, a) := by
      simp only [map23_apply, map12_apply, hL3, hL2, hL1]
    have hRHS : map12 r (map23 r (map12 r (t', v', u'))) = (c, b, a) := by
      simp only [map12_apply, map23_apply, hR3, hR2, hR1]
    have h3 := hinj23 (hinj12 (hinj23 ((hybe t' v' u').symm.trans (hRHS.trans hLHS.symm))))
    have h3₁ := Prod.mk.inj h3; have h3₂ := Prod.mk.inj h3₁.2
    change map12 R (map23 R (map12 R ((a, false), (b, false), (c, false)))) =
      map23 R (map12 R (map23 R ((a, false), (b, false), (c, false))))
    simp only [R, map12_apply, map23_apply, e1, e2, e3, f1, f2, f3, h3₁.1, h3₂.1, h3₂.2]
  · -- (-, -, +)
    obtain ⟨p, q, e1, hL1⟩ := signedYBESol_ff_exists hr.2.1 hr.2.2 hb a b
    obtain ⟨s, t, e2, hL2⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb q c
    obtain ⟨u, v, e3, hL3⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb p s
    obtain ⟨b', c', f1, hR1⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb b c
    obtain ⟨u', q', f2, hR2⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb a b'
    obtain ⟨v', t', f3, hR3⟩ := signedYBESol_ff_exists hr.2.1 hr.2.2 hb q' c'
    have hY := hybe q p u
    simp only [map12_apply, map23_apply, hL1, hL3, hL2] at hY
    have hY₁ := Prod.mk.inj hY; have hY₂ := Prod.mk.inj hY₁.2
    have hau1 : (r (a, u)).1 = b' := (hr.2.1 b).1 (hY₁.1.trans (congrArg Prod.fst hR1).symm)
    have hu : u = u' := (hr.2.1 a).1 (hau1.trans (congrArg Prod.fst hR2).symm)
    have htv : r (t, v) = (c', q') := by
      have hb2 : (r (b, (r (a, u)).1)).2 = c' := by rw [hau1, hR1]
      have hau2 : (r (a, u)).2 = q' := by rw [hu, hR2]
      exact Prod.ext (hY₂.1.symm.trans hb2) (hY₂.2.symm.trans hau2)
    have hp := Prod.mk.inj (hb.1 (htv.trans hR3.symm))
    change map12 R (map23 R (map12 R ((a, false), (b, false), (c, true)))) =
      map23 R (map12 R (map23 R ((a, false), (b, false), (c, true))))
    simp only [R, map12_apply, map23_apply, e1, e2, e3, f1, f2, f3, hu, hp.1, hp.2]
  · -- (-, +, -)
    obtain ⟨p, q, e1, hL1⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb a b
    obtain ⟨s, t, e2, hL2⟩ := signedYBESol_ff_exists hr.2.1 hr.2.2 hb q c
    obtain ⟨u, v, e3, hL3⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb p s
    obtain ⟨b', c', f1, hR1⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb b c
    obtain ⟨u', q', f2, hR2⟩ := signedYBESol_ff_exists hr.2.1 hr.2.2 hb a b'
    obtain ⟨v', t', f3, hR3⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb q' c'
    let wz := (Equiv.ofBijective _ hb).symm (c', t)
    have hwz : r (wz.1, wz.2) = (c', t) := (Equiv.ofBijective _ hb).apply_symm_apply (c', t)
    have hY := hybe wz.1 wz.2 s
    have h1 : map12 r (map23 r (map12 r (wz.1, wz.2, s))) = (b', b, q) := by
      simp only [map12_apply, map23_apply, hwz, hL2, hR1]
    have h2 : map23 r (map12 r (q', u', p)) = (b', b, q) := by
      simp only [map12_apply, map23_apply, hR2, hL1]
    have hstep := hinj12 (hinj23 (hY.symm.trans (h1.trans h2.symm)))
    simp only [map23_apply, Prod.mk.injEq] at hstep
    have hq'z : r (q', wz.2) = (c', t) := hstep.1 ▸ hwz
    have hzs : r (wz.2, s) = (u', p) := Prod.ext hstep.2.1 hstep.2.2
    have hzv' : wz.2 = v' :=
      (hr.2.1 q').1 ((congrArg Prod.fst hq'z).trans (congrArg Prod.fst hR3).symm)
    have ht : t = t' := by
      have h := hR3; rw [← hzv'] at h
      exact congrArg Prod.snd (hq'z.symm.trans h)
    have hzv : wz.2 = v :=
      (hr.2.2 s).1 ((congrArg Prod.snd hzs).trans (congrArg Prod.snd hL3).symm)
    have hu : u = u' := by
      have h := hL3; rw [← hzv] at h
      exact congrArg Prod.fst (h.symm.trans hzs)
    have hv : v = v' := hzv.symm.trans hzv'
    change map12 R (map23 R (map12 R ((a, false), (b, true), (c, false)))) =
      map23 R (map12 R (map23 R ((a, false), (b, true), (c, false))))
    simp only [R, map12_apply, map23_apply, e1, e2, e3, f1, f2, f3, hu, hv, ht]
  · -- (-, +, +)
    obtain ⟨p, q, e1, hL1⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb a b
    obtain ⟨s, t, e2, hL2⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb q c
    let u := (R ((p, true), (s, true))).1.1; let v := (R ((p, true), (s, true))).2.1
    have hL3 : r (p, s) = (u, v) := rfl
    let b' := (R ((b, true), (c, true))).1.1; let c' := (R ((b, true), (c, true))).2.1
    have hR1 : r (b, c) = (b', c') := rfl
    obtain ⟨u', q', f2, hR2⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb a b'
    obtain ⟨v', t', f3, hR3⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb q' c'
    have hY := hybe a p s
    simp only [map12_apply, map23_apply, hL1, hL2, hL3, hR1] at hY
    have hY₁ := Prod.mk.inj hY; have hY₂ := Prod.mk.inj hY₁.2
    have hu : u = u' := (hr.2.1 a).1 (hY₁.1.symm.trans (congrArg Prod.fst hR2).symm)
    have hq : (r (a, u)).2 = q' := by rw [hu, hR2]
    have hqvt : r (q', v) = (c', t) := by rw [← hq]; exact Prod.ext hY₂.1.symm hY₂.2.symm
    have hv : v = v' :=
      (hr.2.1 q').1 ((congrArg Prod.fst hqvt).trans (congrArg Prod.fst hR3).symm)
    have ht : t = t' := by
      have h := hR3; rw [← hv] at h
      exact congrArg Prod.snd (hqvt.symm.trans h)
    have e3 : R ((p, true), (s, true)) = ((u, true), (v, true)) := rfl
    have f1 : R ((b, true), (c, true)) = ((b', true), (c', true)) := rfl
    change map12 R (map23 R (map12 R ((a, false), (b, true), (c, true)))) =
      map23 R (map12 R (map23 R ((a, false), (b, true), (c, true))))
    simp only [R, map12_apply, map23_apply, e1, e2, e3, f1, f2, f3, hu, hv, ht]
  · -- (+, -, -)
    obtain ⟨p, q, e1, hL1⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb a b
    obtain ⟨s, t, e2, hL2⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb q c
    obtain ⟨u, v, e3, hL3⟩ := signedYBESol_ff_exists hr.2.1 hr.2.2 hb p s
    obtain ⟨b', c', f1, hR1⟩ := signedYBESol_ff_exists hr.2.1 hr.2.2 hb b c
    obtain ⟨u', q', f2, hR2⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb a b'
    obtain ⟨v', t', f3, hR3⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb q' c'
    have hY := hybe t c' b'
    have h2 : map23 r (map12 r (map23 r (t, c', b'))) = (s, p, a) := by
      simp only [map12_apply, map23_apply, hR1, hL2, hL1]
    have h1 : map12 r (v, u, a) = (s, p, a) := by simp only [map12_apply, hL3]
    have hstep := hinj12 (hY.trans (h2.trans h1.symm))
    simp only [map12_apply, map23_apply, Prod.mk.injEq] at hstep
    have h2b' : r ((r (t, c')).2, b') = (u, a) := Prod.ext hstep.2.1 hstep.2.2
    have hyq' : (r (t, c')).2 = q' :=
      (hr.2.2 b').1 ((congrArg Prod.snd h2b').trans (congrArg Prod.snd hR2).symm)
    have hu : u = u' := by
      have h := h2b'; rw [hyq'] at h
      exact congrArg Prod.fst (h.symm.trans hR2)
    have htc' : r (t, c') = (v, q') := Prod.ext hstep.1 hyq'
    have ht : t = t' :=
      (hr.2.2 c').1 ((congrArg Prod.snd htc').trans (congrArg Prod.snd hR3).symm)
    have hv : v = v' := by
      have h := htc'; rw [ht] at h
      exact congrArg Prod.fst (h.symm.trans hR3)
    change map12 R (map23 R (map12 R ((a, true), (b, false), (c, false)))) =
      map23 R (map12 R (map23 R ((a, true), (b, false), (c, false))))
    simp only [R, map12_apply, map23_apply, e1, e2, e3, f1, f2, f3, hu, hv, ht]
  · -- (+, -, +)
    obtain ⟨p, q, e1, hL1⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb a b
    let s := (R ((q, true), (c, true))).1.1; let t := (R ((q, true), (c, true))).2.1
    have hL2 : r (q, c) = (s, t) := rfl
    obtain ⟨u, v, e3, hL3⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb p s
    obtain ⟨b', c', f1, hR1⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb b c
    let u' := (R ((a, true), (b', true))).1.1; let q' := (R ((a, true), (b', true))).2.1
    have hR2 : r (a, b') = (u', q') := rfl
    obtain ⟨v', t', f3, hR3⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb q' c'
    have hY := hybe q b b'
    simp only [map12_apply, map23_apply, hL1, hR2, hR1, hL2] at hY
    have hY₁ := Prod.mk.inj hY; have hY₂ := Prod.mk.inj hY₁.2
    have hu : u' = u := (hr.2.1 p).1 (hY₁.1.trans (congrArg Prod.fst hL3).symm)
    have hpv : r (p, u') = (s, v) := by rw [hu, hL3]
    have htc' : r (t, c') = (v, q') :=
      Prod.ext (hY₂.1.symm.trans (congrArg Prod.snd hpv)) hY₂.2.symm
    have ht : t = t' :=
      (hr.2.2 c').1 ((congrArg Prod.snd htc').trans (congrArg Prod.snd hR3).symm)
    have hv : v = v' := by
      have h := htc'; rw [ht] at h
      exact congrArg Prod.fst (h.symm.trans hR3)
    have e2 : R ((q, true), (c, true)) = ((s, true), (t, true)) := rfl
    have f2 : R ((a, true), (b', true)) = ((u', true), (q', true)) := rfl
    change map12 R (map23 R (map12 R ((a, true), (b, false), (c, true)))) =
      map23 R (map12 R (map23 R ((a, true), (b, false), (c, true))))
    simp only [R, map12_apply, map23_apply, e1, e2, e3, f1, f2, f3, hu, hv, ht]
  · -- (+, +, -)
    let p := (R ((a, true), (b, true))).1.1; let q := (R ((a, true), (b, true))).2.1
    have hL1 : r (a, b) = (p, q) := rfl
    obtain ⟨s, t, e2, hL2⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb q c
    obtain ⟨u, v, e3, hL3⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb p s
    obtain ⟨b', c', f1, hR1⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb b c
    obtain ⟨u', q', f2, hR2⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb a b'
    let v' := (R ((q', true), (c', true))).1.1; let t' := (R ((q', true), (c', true))).2.1
    have hR3 : r (q', c') = (v', t') := rfl
    have hY := hybe q' c' c
    simp only [map12_apply, map23_apply, hR3, hR1, hR2, hL1] at hY
    have ht : t' = t :=
      (hr.2.2 c).1 ((Prod.mk.inj (Prod.mk.inj hY).2).2.trans (congrArg Prod.snd hL2).symm)
    have ht'c : r (t', c) = (s, q) := by rw [ht, hL2]
    rw [ht'c] at hY
    have hv'sp : r (v', s) = (u', p) :=
      Prod.ext (Prod.mk.inj hY).1 (Prod.mk.inj (Prod.mk.inj hY).2).1
    have hv : v' = v :=
      (hr.2.2 s).1 ((congrArg Prod.snd hv'sp).trans (congrArg Prod.snd hL3).symm)
    have hu : u' = u := by
      have h := hv'sp; rw [hv] at h
      exact congrArg Prod.fst (h.symm.trans hL3)
    have e1 : R ((a, true), (b, true)) = ((p, true), (q, true)) := rfl
    have f3 : R ((q', true), (c', true)) = ((v', true), (t', true)) := rfl
    change map12 R (map23 R (map12 R ((a, true), (b, true), (c, false)))) =
      map23 R (map12 R (map23 R ((a, true), (b, true), (c, false))))
    simp only [R, map12_apply, map23_apply, e1, e2, e3, f1, f2, f3, hu, hv, ht]
  · -- (+, +, +)
    have hY := hybe a b c
    simp only [map12_apply, map23_apply] at hY ⊢
    change (((r ((r (a, b)).1, (r ((r (a, b)).2, c)).1)).1, true),
        ((r ((r (a, b)).1, (r ((r (a, b)).2, c)).1)).2, true), ((r ((r (a, b)).2, c)).2, true)) =
      (((r (a, (r (b, c)).1)).1, true),
        ((r ((r (a, (r (b, c)).1)).2, (r (b, c)).2)).1, true),
        ((r ((r (a, (r (b, c)).1)).2, (r (b, c)).2)).2, true))
    rw [Prod.mk.inj hY |>.1, (Prod.mk.inj (Prod.mk.inj hY).2).1,
      (Prod.mk.inj (Prod.mk.inj hY).2).2]

end SignedYBESol

/-! ### Section 2: The Structure Group $G(X, r)$ and Lu--Yan--Zhu's Braided Group Theorem -/

section StructureGroup

variable {X : Type*}

/-- Signed monoid rewriting rules on `FreeMonoid (X × Bool)` combining free-group cancellation with
positive generator relations `of (a, true) * of (b, true) = of (c, true) * of (d, true)`. -/
@[expose]
def signedStructureRel (r : X × X → X × X) (u v : FreeMonoid (X × Bool)) : Prop :=
  PaperLib.FreeMonoid.freeGroupCancelRel X u v ∨
    ∃ a b : X,
      u = FreeMonoid.of (a, true) * FreeMonoid.of (b, true) ∧
      v = FreeMonoid.of (ybeLeft r a b, true) * FreeMonoid.of (ybeRight r b a, true)

private theorem signedStructureRel_sound {r : X × X → X × X} ⦃l r₀ : FreeMonoid (X × Bool)⦄
    (h : signedStructureRel r l r₀) :
    PresentedGroup.mk (ybeGroupRel r) (PaperLib.FreeMonoid.toFreeGroup l) =
      PresentedGroup.mk (ybeGroupRel r) (PaperLib.FreeMonoid.toFreeGroup r₀) := by
  rcases h with hc | ⟨a, b, rfl, rfl⟩
  · rw [PaperLib.FreeMonoid.thueEquiv_freeGroupCancelRel_iff.mp (.of_rule hc)]
  · simp only [map_mul, PaperLib.FreeMonoid.toFreeGroup_of_true]
    have hmul := congrArg (StructureGroup.equivPresentedGroup r)
      (StructureGroup.of_mul_of_eq r a b)
    simp only [map_mul, StructureGroup.equivPresentedGroup_of] at hmul
    exact hmul

private theorem signedStructureRel_inv (r : X × X → X × X) (a : X × Bool) :
    PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
      (FreeMonoid.of a * FreeMonoid.of (PaperLib.FreeMonoid.signedInv a)) 1 :=
  .of_rule (Or.inl (PaperLib.FreeMonoid.freeGroupCancelRel_of a))

private theorem signedStructureRel_rel (r : X × X → X × X)
    (s : FreeGroup X) (hs : s ∈ ybeGroupRel r) :
    ∃ w : FreeMonoid (X × Bool),
      PaperLib.FreeMonoid.toFreeGroup w = s ∧
        PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r) w 1 := by
  rcases (mem_ybeGroupRel_iff r s).mp hs with ⟨a, b, rfl⟩
  let c := ybeLeft r a b
  let d := ybeRight r b a
  refine ⟨FreeMonoid.of (a, true) * FreeMonoid.of (b, true) *
      (FreeMonoid.of (d, false) * FreeMonoid.of (c, false)), ?_, ?_⟩
  · simp only [map_mul, PaperLib.FreeMonoid.toFreeGroup_of_true,
      PaperLib.FreeMonoid.toFreeGroup_of_false, mul_inv_rev, c, d]
    rfl
  · have h1 : PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.of (a, true) * FreeMonoid.of (b, true))
        (FreeMonoid.of (c, true) * FreeMonoid.of (d, true)) :=
      .of_rule (Or.inr ⟨a, b, rfl, rfl⟩)
    have h2 : PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.of (c, true) * (FreeMonoid.of (d, true) * FreeMonoid.of (d, false)) *
          FreeMonoid.of (c, false))
        (FreeMonoid.of (c, true) * 1 * FreeMonoid.of (c, false)) :=
      ((PaperLib.FreeMonoid.ThueEquiv.refl _).mul
        (signedStructureRel_inv r (d, true))).mul (PaperLib.FreeMonoid.ThueEquiv.refl _)
    have h3 : PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.of (c, true) * FreeMonoid.of (c, false)) 1 :=
      signedStructureRel_inv r (c, true)
    have h1' := h1.mul (PaperLib.FreeMonoid.ThueEquiv.refl
      (FreeMonoid.of (d, false) * FreeMonoid.of (c, false)))
    simp only [mul_assoc] at h1' h2 ⊢
    exact h1'.trans (h2.trans h3)

/-- Canonical multiplicative isomorphism
$G(X, r) \simeq^* \mathrm{PresentedMonoid}(\mathrm{signedStructureRel}\,r)$. -/
def structureGroupEquivPresentedMonoid (r : X × X → X × X) :
    StructureGroup r ≃* PresentedMonoid (signedStructureRel r) :=
  (StructureGroup.equivPresentedGroup r).trans
    (PaperLib.FreeMonoid.presentedMonoidEquivPresentedGroupOfRel
      (signedStructureRel_sound (r := r)) (signedStructureRel_inv r)
      (signedStructureRel_rel r)).symm

private theorem structureGroupEquivPresentedMonoid_of (r : X × X → X × X) (x : X) :
    structureGroupEquivPresentedMonoid r (StructureGroup.of r x) =
      PresentedMonoid.of (signedStructureRel r) (x, true) := by
  dsimp only [structureGroupEquivPresentedMonoid]
  rw [MulEquiv.trans_apply, StructureGroup.equivPresentedGroup_of]
  change (PaperLib.FreeMonoid.presentedMonoidEquivPresentedGroupOfRel
      (signedStructureRel_sound (r := r)) (signedStructureRel_inv r)
      (signedStructureRel_rel r)).symm
    (PresentedGroup.mk (ybeGroupRel r) (FreeGroup.mk [(x, true)])) = _
  rw [PaperLib.FreeMonoid.presentedMonoidEquivPresentedGroupOfRel_symm_mk]
  rfl

private theorem structureGroupEquivPresentedMonoid_symm_of (r : X × X → X × X)
    (z : X) (ε : Bool) :
    (structureGroupEquivPresentedMonoid r).symm
        (PresentedMonoid.of (signedStructureRel r) (z, ε)) =
      if ε then StructureGroup.of r z else (StructureGroup.of r z)⁻¹ := by
  dsimp only [structureGroupEquivPresentedMonoid]
  rw [MulEquiv.symm_trans_apply, MulEquiv.symm_symm]
  cases ε
  · change (StructureGroup.equivPresentedGroup r).symm
        (PaperLib.FreeMonoid.presentedMonoidEquivPresentedGroupOfRel
          (signedStructureRel_sound (r := r)) (signedStructureRel_inv r)
          (signedStructureRel_rel r)
          (PresentedMonoid.mk (signedStructureRel r) (FreeMonoid.of (z, false)))) =
      (StructureGroup.of r z)⁻¹
    rw [PaperLib.FreeMonoid.presentedMonoidEquivPresentedGroupOfRel_mk,
      PaperLib.FreeMonoid.toFreeGroup_of_false, map_inv, map_inv,
      show PresentedGroup.mk (ybeGroupRel r) (FreeGroup.of z) =
        PresentedGroup.of (rels := ybeGroupRel r) z from rfl,
      StructureGroup.equivPresentedGroup_symm_of]
  · change (StructureGroup.equivPresentedGroup r).symm
        (PaperLib.FreeMonoid.presentedMonoidEquivPresentedGroupOfRel
          (signedStructureRel_sound (r := r)) (signedStructureRel_inv r)
          (signedStructureRel_rel r)
          (PresentedMonoid.mk (signedStructureRel r) (FreeMonoid.of (z, true)))) =
      StructureGroup.of r z
    rw [PaperLib.FreeMonoid.presentedMonoidEquivPresentedGroupOfRel_mk,
      PaperLib.FreeMonoid.toFreeGroup_of_true,
      show PresentedGroup.mk (ybeGroupRel r) (FreeGroup.of z) =
        PresentedGroup.of (rels := ybeGroupRel r) z from rfl,
      StructureGroup.equivPresentedGroup_symm_of]

private theorem listSlideR_freeGroupCancelRel_step {r : X × X → X × X}
    (hL : ∀ x : X, Function.Bijective (ybeLeft r x))
    (hR : ∀ y : X, Function.Bijective (ybeRight r y)) (hb : Function.Bijective r)
    (y : X × Bool) (x : X) (ε : Bool) :
    let R := signedYBESol hL hR hb
    let l := FreeMonoid.of (x, ε) * FreeMonoid.of (PaperLib.FreeMonoid.signedInv (x, ε))
    PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.ofList (listSlideR R y l.toList).1) 1 ∧
      (listSlideR R y l.toList).2 = y := by
  let R := signedYBESol hL hR hb
  rcases y with ⟨a, ea⟩
  cases ea <;> cases ε
  · obtain ⟨c, d, h1, hr1⟩ := signedYBESol_ff_exists hL hR hb a x
    have h2 : R ((d, false), (x, true)) = ((c, true), (a, false)) :=
      (signedYBESol_ft_eq_iff hL hR hb d x c a).mpr hr1
    have hs : listSlideR R (a, false) [(x, false), (x, true)] =
        ([(c, false), (c, true)], (a, false)) := by
      simp only [R, listSlideR_cons, listSlideR_nil, h1, h2]
    change PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.ofList (listSlideR R (a, false) [(x, false), (x, true)]).1) 1 ∧
      (listSlideR R (a, false) [(x, false), (x, true)]).2 = (a, false)
    rw [hs]; exact ⟨signedStructureRel_inv r (c, false), rfl⟩
  · obtain ⟨c, d, h1, hr1⟩ := signedYBESol_ft_exists hL hR hb a x
    have h2 : R ((d, false), (x, false)) = ((c, false), (a, false)) :=
      (signedYBESol_ff_eq_iff hL hR hb d x c a).mpr hr1
    have hs : listSlideR R (a, false) [(x, true), (x, false)] =
        ([(c, true), (c, false)], (a, false)) := by
      simp only [R, listSlideR_cons, listSlideR_nil, h1, h2]
    change PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.ofList (listSlideR R (a, false) [(x, true), (x, false)]).1) 1 ∧
      (listSlideR R (a, false) [(x, true), (x, false)]).2 = (a, false)
    rw [hs]; exact ⟨signedStructureRel_inv r (c, true), rfl⟩
  · obtain ⟨c, d, h1, hr1⟩ := signedYBESol_tf_exists hL hR hb a x
    have h2 : R ((d, true), (x, true)) = ((c, true), (a, true)) :=
      (signedYBESol_tt_eq_iff hL hR hb d x c a).mpr hr1
    have hs : listSlideR R (a, true) [(x, false), (x, true)] =
        ([(c, false), (c, true)], (a, true)) := by
      simp only [R, listSlideR_cons, listSlideR_nil, h1, h2]
    change PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.ofList (listSlideR R (a, true) [(x, false), (x, true)]).1) 1 ∧
      (listSlideR R (a, true) [(x, false), (x, true)]).2 = (a, true)
    rw [hs]; exact ⟨signedStructureRel_inv r (c, false), rfl⟩
  · let c := ybeLeft r a x; let d := ybeRight r x a
    have h1 : R ((a, true), (x, true)) = ((c, true), (d, true)) := rfl
    have h2 : R ((d, true), (x, false)) = ((c, false), (a, true)) :=
      (signedYBESol_tf_eq_iff hL hR hb d x c a).mpr rfl
    have hs : listSlideR R (a, true) [(x, true), (x, false)] =
        ([(c, true), (c, false)], (a, true)) := by
      simp only [R, listSlideR_cons, listSlideR_nil, h1, h2]
    change PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.ofList (listSlideR R (a, true) [(x, true), (x, false)]).1) 1 ∧
      (listSlideR R (a, true) [(x, true), (x, false)]).2 = (a, true)
    rw [hs]; exact ⟨signedStructureRel_inv r (c, true), rfl⟩

private theorem listExtendR_freeGroupCancelRel_stepR {r : X × X → X × X}
    (hL : ∀ x : X, Function.Bijective (ybeLeft r x))
    (hR : ∀ y : X, Function.Bijective (ybeRight r y)) (hb : Function.Bijective r)
    (x : X) (ε : Bool) (y : X × Bool) :
    let R := signedYBESol hL hR hb
    let l := FreeMonoid.of (x, ε) * FreeMonoid.of (PaperLib.FreeMonoid.signedInv (x, ε))
    (listExtendR R l.toList [y]).1 = [y] ∧
      PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.ofList (listExtendR R l.toList [y]).2) 1 := by
  let R := signedYBESol hL hR hb
  rcases y with ⟨b, eb⟩
  cases ε <;> cases eb
  · obtain ⟨y₁, v₂, h1, hr1⟩ := signedYBESol_tf_exists hL hR hb x b
    have h2 : R ((x, false), (y₁, false)) = ((b, false), (v₂, false)) :=
      (signedYBESol_ff_eq_iff hL hR hb x y₁ b v₂).mpr hr1
    have hs : listExtendR R [(x, false), (x, true)] [(b, false)] =
        ([(b, false)], [(v₂, false), (v₂, true)]) := by
      simp only [R, listExtendR_cons_left, listExtendR_nil_left, listSlideR_cons, listSlideR_nil,
        h1, h2]
    change (listExtendR R [(x, false), (x, true)] [(b, false)]).1 = [(b, false)] ∧
      PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.ofList (listExtendR R [(x, false), (x, true)] [(b, false)]).2) 1
    rw [hs]; exact ⟨rfl, signedStructureRel_inv r (v₂, false)⟩
  · let y₁ := ybeLeft r x b; let v₂ := ybeRight r b x
    have h1 : R ((x, true), (b, true)) = ((y₁, true), (v₂, true)) := rfl
    have h2 : R ((x, false), (y₁, true)) = ((b, true), (v₂, false)) :=
      (signedYBESol_ft_eq_iff hL hR hb x y₁ b v₂).mpr rfl
    have hs : listExtendR R [(x, false), (x, true)] [(b, true)] =
        ([(b, true)], [(v₂, false), (v₂, true)]) := by
      simp only [R, listExtendR_cons_left, listExtendR_nil_left, listSlideR_cons, listSlideR_nil,
        h1, h2]
    change (listExtendR R [(x, false), (x, true)] [(b, true)]).1 = [(b, true)] ∧
      PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.ofList (listExtendR R [(x, false), (x, true)] [(b, true)]).2) 1
    rw [hs]; exact ⟨rfl, signedStructureRel_inv r (v₂, false)⟩
  · obtain ⟨y₁, v₂, h1, hr1⟩ := signedYBESol_ff_exists hL hR hb x b
    have h2 : R ((x, true), (y₁, false)) = ((b, false), (v₂, true)) :=
      (signedYBESol_tf_eq_iff hL hR hb x y₁ b v₂).mpr hr1
    have hs : listExtendR R [(x, true), (x, false)] [(b, false)] =
        ([(b, false)], [(v₂, true), (v₂, false)]) := by
      simp only [R, listExtendR_cons_left, listExtendR_nil_left, listSlideR_cons, listSlideR_nil,
        h1, h2]
    change (listExtendR R [(x, true), (x, false)] [(b, false)]).1 = [(b, false)] ∧
      PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.ofList (listExtendR R [(x, true), (x, false)] [(b, false)]).2) 1
    rw [hs]; exact ⟨rfl, signedStructureRel_inv r (v₂, true)⟩
  · obtain ⟨y₁, v₂, h1, hr1⟩ := signedYBESol_ft_exists hL hR hb x b
    have h2 : R ((x, true), (y₁, true)) = ((b, true), (v₂, true)) :=
      (signedYBESol_tt_eq_iff hL hR hb x y₁ b v₂).mpr hr1
    have hs : listExtendR R [(x, true), (x, false)] [(b, true)] =
        ([(b, true)], [(v₂, true), (v₂, false)]) := by
      simp only [R, listExtendR_cons_left, listExtendR_nil_left, listSlideR_cons, listSlideR_nil,
        h1, h2]
    change (listExtendR R [(x, true), (x, false)] [(b, true)]).1 = [(b, true)] ∧
      PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.ofList (listExtendR R [(x, true), (x, false)] [(b, true)]).2) 1
    rw [hs]; exact ⟨rfl, signedStructureRel_inv r (v₂, true)⟩

private theorem listSlideR_signedStructureRel_step {r : X × X → X × X}
    (hr : IsNondegenerateYBESolution r) (hb : Function.Bijective r)
    (y : X × Bool) (l r₀ : FreeMonoid (X × Bool)) (h : signedStructureRel r l r₀) :
    let R := signedYBESol hr.2.1 hr.2.2 hb
    PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.ofList (listSlideR R y l.toList).1)
        (FreeMonoid.ofList (listSlideR R y r₀.toList).1) ∧
      (listSlideR R y l.toList).2 = (listSlideR R y r₀.toList).2 := by
  let R := signedYBESol hr.2.1 hr.2.2 hb
  rcases h with ⟨rfl, g, rfl⟩ | ⟨a, b, rfl, rfl⟩
  · simpa only [FreeMonoid.toList_one, listSlideR_nil, FreeMonoid.ofList_nil] using
      listSlideR_freeGroupCancelRel_step hr.2.1 hr.2.2 hb y g.1 g.2
  · rcases y with ⟨x, ex⟩
    cases ex
    · obtain ⟨u₁, x₁, hc1, hr1⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb x a
      obtain ⟨u₂, x₂, hc2, hr2⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb x₁ b
      let c := ybeLeft r a b; let d := ybeRight r b a
      obtain ⟨v₁, y₁, hc3, hr3⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb x c
      obtain ⟨v₂, y₂, hc4, hr4⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb y₁ d
      have hY := (isYBESolution_iff_forall r).mp hr.1 x u₁ u₂
      simp only [map12_apply, map23_apply, hr1, hr2] at hY
      have hcd : r (a, b) = (c, d) := rfl
      rw [hcd] at hY
      have hY₁ := Prod.mk.inj hY
      have huv1 : (r (u₁, u₂)).1 = v₁ :=
        (hr.2.1 x).1 (hY₁.1.symm.trans (congrArg Prod.fst hr3).symm)
      have hry1 : (r (x, (r (u₁, u₂)).1)).2 = y₁ := by rw [huv1, hr3]
      have hsec : r (y₁, (r (u₁, u₂)).2) = (d, x₂) := by
        rw [← hry1]
        have hY₂ := Prod.mk.inj hY₁.2
        exact Prod.ext hY₂.1.symm hY₂.2.symm
      have huv2 : (r (u₁, u₂)).2 = v₂ :=
        (hr.2.1 y₁).1 ((congrArg Prod.fst hsec).trans (congrArg Prod.fst hr4).symm)
      have hx2y2 : x₂ = y₂ := by
        have h := hr4; rw [← huv2] at h
        exact congrArg Prod.snd (hsec.symm.trans h)
      have hru : r (u₁, u₂) = (v₁, v₂) := Prod.ext huv1 huv2
      change PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
          (FreeMonoid.ofList (listSlideR R (x, false) [(a, true), (b, true)]).1)
          (FreeMonoid.ofList (listSlideR R (x, false) [(c, true), (d, true)]).1) ∧
        (listSlideR R (x, false) [(a, true), (b, true)]).2 =
          (listSlideR R (x, false) [(c, true), (d, true)]).2
      simp only [R, listSlideR_cons, listSlideR_nil, hc1, hc2, hc3, hc4]
      refine ⟨PaperLib.FreeMonoid.ThueEquiv.of_rule (Or.inr ⟨u₁, u₂, rfl, ?_⟩),
        congrArg (·, false) hx2y2⟩
      rw [show FreeMonoid.ofList [(v₁, true), (v₂, true)] =
          FreeMonoid.of (v₁, true) * FreeMonoid.of (v₂, true) from rfl,
        show ybeLeft r u₁ u₂ = v₁ from congrArg Prod.fst hru,
        show ybeRight r u₂ u₁ = v₂ from congrArg Prod.snd hru]
    · have hY := (isYBESolution_iff_forall r).mp hr.1 x a b
      simp only [map12_apply, map23_apply] at hY
      have hY₁ := Prod.mk.inj hY; have hY₂ := Prod.mk.inj hY₁.2
      change PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
          (FreeMonoid.ofList (listSlideR R (x, true) [(a, true), (b, true)]).1)
          (FreeMonoid.ofList (listSlideR R (x, true) [(ybeLeft r a b, true),
            (ybeRight r b a, true)]).1) ∧
        (listSlideR R (x, true) [(a, true), (b, true)]).2 =
          (listSlideR R (x, true) [(ybeLeft r a b, true), (ybeRight r b a, true)]).2
      simp only [listSlideR_cons, listSlideR_nil, R, signedYBESol_tt, ybeLeft_apply, ybeRight_apply]
      refine ⟨PaperLib.FreeMonoid.ThueEquiv.of_rule
        (Or.inr ⟨(r (x, a)).1, (r ((r (x, a)).2, b)).1, rfl, ?_⟩),
        congrArg (·, true) hY₂.2⟩
      rw [show FreeMonoid.ofList [((r (x, (r (a, b)).1)).1, true),
          ((r ((r (x, (r (a, b)).1)).2, (r (a, b)).2)).1, true)] =
          FreeMonoid.of ((r (x, (r (a, b)).1)).1, true) *
            FreeMonoid.of ((r ((r (x, (r (a, b)).1)).2, (r (a, b)).2)).1, true) from rfl,
        ybeLeft_apply, ybeRight_apply, hY₁.1, hY₂.1]

private theorem listExtendR_signedStructureRel_stepR {r : X × X → X × X}
    (hr : IsNondegenerateYBESolution r) (hb : Function.Bijective r)
    (l r₀ : FreeMonoid (X × Bool)) (y : X × Bool) (h : signedStructureRel r l r₀) :
    let R := signedYBESol hr.2.1 hr.2.2 hb
    (listExtendR R l.toList [y]).1 = (listExtendR R r₀.toList [y]).1 ∧
      PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.ofList (listExtendR R l.toList [y]).2)
        (FreeMonoid.ofList (listExtendR R r₀.toList [y]).2) := by
  let R := signedYBESol hr.2.1 hr.2.2 hb
  rcases h with ⟨rfl, g, rfl⟩ | ⟨a, b, rfl, rfl⟩
  · simpa only [FreeMonoid.toList_one, listExtendR_nil_left, FreeMonoid.ofList_nil] using
      listExtendR_freeGroupCancelRel_stepR hr.2.1 hr.2.2 hb g.1 g.2 y
  · rcases y with ⟨x, ex⟩
    cases ex
    · obtain ⟨w₁, y₁, hc1, hr1⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb b x
      obtain ⟨w₂, y₂, hc2, hr2⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb a w₁
      let c := ybeLeft r a b; let d := ybeRight r b a
      obtain ⟨z₁, t₁, hc3, hr3⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb d x
      obtain ⟨z₂, t₂, hc4, hr4⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb c z₁
      have hY := (isYBESolution_iff_forall r).mp hr.1 y₂ y₁ x
      simp only [map12_apply, map23_apply, hr1, hr2] at hY
      have hcd : r (a, b) = (c, d) := rfl
      rw [hcd] at hY
      have hY₁ := Prod.mk.inj hY; have hY₂ := Prod.mk.inj hY₁.2
      have hq : (r (y₂, y₁)).2 = t₁ :=
        (hr.2.2 x).1 (hY₂.2.trans (congrArg Prod.snd hr3).symm)
      have hqz : (r ((r (y₂, y₁)).2, x)).1 = z₁ := by rw [hq, hr3]
      have hpfst : r ((r (y₂, y₁)).1, z₁) = (w₂, c) := by
        rw [← hqz]
        exact Prod.ext hY₁.1 hY₂.1
      have hp : (r (y₂, y₁)).1 = t₂ :=
        (hr.2.2 z₁).1 ((congrArg Prod.snd hpfst).trans (congrArg Prod.snd hr4).symm)
      have hw2z2 : w₂ = z₂ := by
        have h := hr4; rw [← hp] at h
        exact congrArg Prod.fst (hpfst.symm.trans h)
      have hry : r (y₂, y₁) = (t₂, t₁) := Prod.ext hp hq
      change (listExtendR R [(a, true), (b, true)] [(x, false)]).1 =
          (listExtendR R [(c, true), (d, true)] [(x, false)]).1 ∧
        PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
          (FreeMonoid.ofList (listExtendR R [(a, true), (b, true)] [(x, false)]).2)
          (FreeMonoid.ofList (listExtendR R [(c, true), (d, true)] [(x, false)]).2)
      simp only [R, listExtendR_cons_left, listExtendR_nil_left, listSlideR_cons, listSlideR_nil,
        hc1, hc2, hc3, hc4]
      refine ⟨congrArg (fun u ↦ [(u, false)]) hw2z2,
        PaperLib.FreeMonoid.ThueEquiv.of_rule (Or.inr ⟨y₂, y₁, rfl, ?_⟩)⟩
      rw [show FreeMonoid.ofList [(t₂, true), (t₁, true)] =
          FreeMonoid.of (t₂, true) * FreeMonoid.of (t₁, true) from rfl,
        show ybeLeft r y₂ y₁ = t₂ from congrArg Prod.fst hry,
        show ybeRight r y₁ y₂ = t₁ from congrArg Prod.snd hry]
    · have hY := (isYBESolution_iff_forall r).mp hr.1 a b x
      simp only [map12_apply, map23_apply] at hY
      have hY₁ := Prod.mk.inj hY; have hY₂ := Prod.mk.inj hY₁.2
      change (listExtendR R [(a, true), (b, true)] [(x, true)]).1 =
          (listExtendR R [(ybeLeft r a b, true), (ybeRight r b a, true)] [(x, true)]).1 ∧
        PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
          (FreeMonoid.ofList (listExtendR R [(a, true), (b, true)] [(x, true)]).2)
          (FreeMonoid.ofList (listExtendR R [(ybeLeft r a b, true),
            (ybeRight r b a, true)] [(x, true)]).2)
      simp only [listExtendR_cons_left, listExtendR_nil_left, listSlideR_cons, listSlideR_nil,
        R, signedYBESol_tt, ybeLeft_apply, ybeRight_apply]
      refine ⟨congrArg (fun u ↦ [(u, true)]) hY₁.1.symm,
        PaperLib.FreeMonoid.ThueEquiv.of_rule
          (Or.inr ⟨(r (a, (r (b, x)).1)).2, (r (b, x)).2, rfl, ?_⟩)⟩
      rw [show FreeMonoid.ofList [((r ((r (a, b)).1, (r ((r (a, b)).2, x)).1)).2, true),
            ((r ((r (a, b)).2, x)).2, true)] =
          FreeMonoid.of ((r ((r (a, b)).1, (r ((r (a, b)).2, x)).1)).2, true) *
            FreeMonoid.of ((r ((r (a, b)).2, x)).2, true) from rfl,
        ybeLeft_apply, ybeRight_apply, hY₂.1, hY₂.2]

private theorem listExtendR_signedStructureRel_congr {r : X × X → X × X}
    (hr : IsNondegenerateYBESolution r) (hb : Function.Bijective r)
    {u₁ u₂ v₁ v₂ : FreeMonoid (X × Bool)}
    (hu : PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r) u₁ u₂)
    (hv : PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r) v₁ v₂) :
    let R := signedYBESol hr.2.1 hr.2.2 hb
    PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.ofList (listExtendR R u₁.toList v₁.toList).1)
        (FreeMonoid.ofList (listExtendR R u₂.toList v₂.toList).1) ∧
      PaperLib.FreeMonoid.ThueEquiv (signedStructureRel r)
        (FreeMonoid.ofList (listExtendR R u₁.toList v₁.toList).2)
        (FreeMonoid.ofList (listExtendR R u₂.toList v₂.toList).2) := by
  have hl := listExtendR_thueEquiv_left (listExtendR_signedStructureRel_stepR hr hb) hu v₁
  have hrr := listExtendR_thueEquiv_right (listSlideR_signedStructureRel_step hr hb) u₂ hv
  exact ⟨hl.1.trans hrr.1, hl.2.trans hrr.2⟩

private noncomputable def signedPMR {r : X × X → X × X} (hr : IsNondegenerateYBESolution r)
    (hb : Function.Bijective r) :
    PresentedMonoid (signedStructureRel r) × PresentedMonoid (signedStructureRel r) →
      PresentedMonoid (signedStructureRel r) × PresentedMonoid (signedStructureRel r) :=
  let R := signedYBESol hr.2.1 hr.2.2 hb
  fun p ↦ Quotient.lift₂
    (fun u v : FreeMonoid (X × Bool) ↦
      (PresentedMonoid.mk _ (FreeMonoid.ofList (listExtendR R u.toList v.toList).1),
        PresentedMonoid.mk _ (FreeMonoid.ofList (listExtendR R u.toList v.toList).2)))
    (fun u₁ v₁ u₂ v₂ hu hv ↦ by
      have hu' := PaperLib.FreeMonoid.presentedMonoid_mk_eq_iff_thueEquiv.mp (Quotient.sound hu)
      have hv' := PaperLib.FreeMonoid.presentedMonoid_mk_eq_iff_thueEquiv.mp (Quotient.sound hv)
      have h := listExtendR_signedStructureRel_congr hr hb hu' hv'
      exact Prod.ext
        (PaperLib.FreeMonoid.presentedMonoid_mk_eq_iff_thueEquiv.mpr h.1)
        (PaperLib.FreeMonoid.presentedMonoid_mk_eq_iff_thueEquiv.mpr h.2))
    p.1 p.2

private theorem signedPMR_mk {r : X × X → X × X} (hr : IsNondegenerateYBESolution r)
    (hb : Function.Bijective r) (u v : FreeMonoid (X × Bool)) :
    signedPMR hr hb (PresentedMonoid.mk (signedStructureRel r) u,
        PresentedMonoid.mk (signedStructureRel r) v) =
      (PresentedMonoid.mk (signedStructureRel r)
          (FreeMonoid.ofList (listExtendR (signedYBESol hr.2.1 hr.2.2 hb) u.toList v.toList).1),
        PresentedMonoid.mk (signedStructureRel r)
          (FreeMonoid.ofList (listExtendR (signedYBESol hr.2.1 hr.2.2 hb)
            u.toList v.toList).2)) :=
  rfl

/-- Lu--Yan--Zhu's unique braided-group map $\bar{r} : G(X, r) \times G(X, r) \to
G(X, r) \times G(X, r)$ extending a bijective non-degenerate Yang--Baxter solution $r$. -/
noncomputable def structureGroupR {r : X × X → X × X} (hr : IsNondegenerateYBESolution r)
    (hb : Function.Bijective r) :
    StructureGroup r × StructureGroup r → StructureGroup r × StructureGroup r :=
  let e := structureGroupEquivPresentedMonoid r
  fun p ↦
    let q := signedPMR hr hb (e p.1, e p.2)
    (e.symm q.1, e.symm q.2)

@[simp]
theorem structureGroupR_of {r : X × X → X × X} (hr : IsNondegenerateYBESolution r)
    (hb : Function.Bijective r) (a b : X) :
    structureGroupR hr hb (StructureGroup.of r a, StructureGroup.of r b) =
      (StructureGroup.of r (ybeLeft r a b), StructureGroup.of r (ybeRight r b a)) := by
  dsimp only [structureGroupR]
  rw [structureGroupEquivPresentedMonoid_of, structureGroupEquivPresentedMonoid_of,
    show PresentedMonoid.of (signedStructureRel r) (a, true) =
      PresentedMonoid.mk (signedStructureRel r) (FreeMonoid.of (a, true)) from rfl,
    show PresentedMonoid.of (signedStructureRel r) (b, true) =
      PresentedMonoid.mk (signedStructureRel r) (FreeMonoid.of (b, true)) from rfl,
    signedPMR_mk]
  simp only [FreeMonoid.toList_of, listExtendR_singleton, ybeLeft_apply, ybeRight_apply,
    signedYBESol_tt, FreeMonoid.ofList_singleton]
  exact Prod.ext
    (structureGroupEquivPresentedMonoid_symm_of r _ true)
    (structureGroupEquivPresentedMonoid_symm_of r _ true)

private theorem signedPMR_mul_eq {r : X × X → X × X} (hr : IsNondegenerateYBESolution r)
    (hb : Function.Bijective r) (a b : PresentedMonoid (signedStructureRel r)) :
    (signedPMR hr hb (a, b)).1 * (signedPMR hr hb (a, b)).2 = a * b := by
  let R := signedYBESol hr.2.1 hr.2.2 hb
  let ψ := (structureGroupEquivPresentedMonoid r).symm
  have hrel : ∀ x y : X × Bool,
      PresentedMonoid.mk (signedStructureRel r) (FreeMonoid.of x) *
          PresentedMonoid.mk (signedStructureRel r) (FreeMonoid.of y) =
        PresentedMonoid.mk (signedStructureRel r) (FreeMonoid.of (R (x, y)).1) *
          PresentedMonoid.mk (signedStructureRel r) (FreeMonoid.of (R (x, y)).2) := by
    intro x y
    apply ψ.injective
    have hψ : ∀ z : X × Bool,
        ψ (PresentedMonoid.mk (signedStructureRel r) (FreeMonoid.of z)) =
          if z.2 then StructureGroup.of r z.1 else (StructureGroup.of r z.1)⁻¹ :=
      fun ⟨z, ε⟩ ↦ structureGroupEquivPresentedMonoid_symm_of r z ε
    simp only [map_mul]
    rcases x with ⟨a, ea⟩; rcases y with ⟨b, eb⟩
    cases ea <;> cases eb
    · obtain ⟨c, d, hR, hr1⟩ := signedYBESol_ff_exists hr.2.1 hr.2.2 hb a b
      dsimp only [R]; rw [hR, hψ, hψ, hψ, hψ]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hg : StructureGroup.of r d * StructureGroup.of r c =
          StructureGroup.of r b * StructureGroup.of r a := by
        simpa only [hr1] using StructureGroup.of_mul_of_eq r d c
      simpa only [mul_inv_rev] using (congrArg Inv.inv hg).symm
    · obtain ⟨c, d, hR, hr1⟩ := signedYBESol_ft_exists hr.2.1 hr.2.2 hb a b
      dsimp only [R]; rw [hR, hψ, hψ, hψ, hψ]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hg : StructureGroup.of r a * StructureGroup.of r c =
          StructureGroup.of r b * StructureGroup.of r d := by
        simpa only [hr1] using StructureGroup.of_mul_of_eq r a c
      exact eq_mul_inv_of_mul_eq ((mul_assoc _ _ _).trans (inv_mul_eq_of_eq_mul hg.symm))
    · obtain ⟨c, d, hR, hr1⟩ := signedYBESol_tf_exists hr.2.1 hr.2.2 hb a b
      dsimp only [R]; rw [hR, hψ, hψ, hψ, hψ]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hg : StructureGroup.of r d * StructureGroup.of r b =
          StructureGroup.of r c * StructureGroup.of r a := by
        simpa only [hr1] using StructureGroup.of_mul_of_eq r d b
      exact eq_inv_mul_of_mul_eq ((mul_assoc _ _ _).symm.trans (mul_inv_eq_of_eq_mul hg.symm))
    · rw [hψ, hψ, hψ, hψ]
      simp only [↓reduceIte]
      exact StructureGroup.of_mul_of_eq r a b
  have hslide : ∀ (x : X × Bool) (bs : List (X × Bool)),
      PresentedMonoid.mk (signedStructureRel r) (FreeMonoid.of x) *
          PresentedMonoid.mk (signedStructureRel r) (FreeMonoid.ofList bs) =
        PresentedMonoid.mk (signedStructureRel r) (FreeMonoid.ofList (listSlideR R x bs).1) *
          PresentedMonoid.mk (signedStructureRel r) (FreeMonoid.of (listSlideR R x bs).2) := by
    intro x bs
    induction bs generalizing x with
    | nil => simp only [listSlideR_nil, FreeMonoid.ofList_nil, map_one, mul_one, one_mul]
    | cons b bs ih =>
        rw [listSlideR_cons]
        have hcons : FreeMonoid.ofList (b :: bs) = FreeMonoid.of b * FreeMonoid.ofList bs := rfl
        have hcons2 : FreeMonoid.ofList ((R (x, b)).1 :: (listSlideR R (R (x, b)).2 bs).1) =
            FreeMonoid.of (R (x, b)).1 * FreeMonoid.ofList (listSlideR R (R (x, b)).2 bs).1 :=
          rfl
        rw [hcons, map_mul, ← mul_assoc, hrel x b, mul_assoc, ih (R (x, b)).2, hcons2, map_mul,
          mul_assoc]
  induction a, b using PresentedMonoid.inductionOn₂ with
  | h u v =>
      change (signedPMR hr hb (PresentedMonoid.mk _ u, PresentedMonoid.mk _ v)).1 *
          (signedPMR hr hb (PresentedMonoid.mk _ u, PresentedMonoid.mk _ v)).2 =
        PresentedMonoid.mk _ u * PresentedMonoid.mk _ v
      rw [signedPMR_mk]
      have hlist : ∀ (as bs : List (X × Bool)),
          PresentedMonoid.mk (signedStructureRel r) (FreeMonoid.ofList (listExtendR R as bs).1) *
              PresentedMonoid.mk (signedStructureRel r)
                (FreeMonoid.ofList (listExtendR R as bs).2) =
            PresentedMonoid.mk (signedStructureRel r) (FreeMonoid.ofList as) *
              PresentedMonoid.mk (signedStructureRel r) (FreeMonoid.ofList bs) := by
        intro as
        induction as with
        | nil =>
            intro bs
            simp only [listExtendR_nil_left, FreeMonoid.ofList_nil, map_one, mul_one, one_mul]
        | cons a as ih =>
            intro bs
            rw [listExtendR_cons_left]
            have hcons : FreeMonoid.ofList (a :: as) = FreeMonoid.of a * FreeMonoid.ofList as := rfl
            have hcons2 : FreeMonoid.ofList
                ((listSlideR R a (listExtendR R as bs).1).2 :: (listExtendR R as bs).2) =
                FreeMonoid.of (listSlideR R a (listExtendR R as bs).1).2 *
                  FreeMonoid.ofList (listExtendR R as bs).2 := rfl
            rw [hcons2, map_mul, ← mul_assoc, ← hslide a (listExtendR R as bs).1, mul_assoc,
              ih bs, hcons, map_mul, mul_assoc]
      simpa only [FreeMonoid.ofList_toList] using hlist u.toList v.toList

/-- Lu--Yan--Zhu (2000, Theorem 4): for any bijective non-degenerate Yang--Baxter solution
$(X, r)$, the structure group $G(X, r)$ equipped with `structureGroupR hr hb` is a braided group. -/
theorem isBraiding_structureGroupR {r : X × X → X × X} (hr : IsNondegenerateYBESolution r)
    (hb : Function.Bijective r) :
    IsBraiding (structureGroupR hr hb) := by
  let e := structureGroupEquivPresentedMonoid r
  rw [isBraiding_iff_actions]
  have h1 : ∀ b : PresentedMonoid (signedStructureRel r), ybeLeft (signedPMR hr hb) 1 b = b := by
    intro b
    induction b using PresentedMonoid.inductionOn with
    | h v =>
        change (signedPMR hr hb (PresentedMonoid.mk _ 1, PresentedMonoid.mk _ v)).1 = _
        rw [signedPMR_mk, FreeMonoid.toList_one, listExtendR_nil_left, FreeMonoid.ofList_toList]
  have h2 : ∀ a b c : PresentedMonoid (signedStructureRel r),
      ybeLeft (signedPMR hr hb) (a * b) c =
        ybeLeft (signedPMR hr hb) a (ybeLeft (signedPMR hr hb) b c) := by
    intro a b c
    induction a, b, c using PresentedMonoid.inductionOn₃ with
    | h u v w =>
        simp only [ybeLeft_apply]
        rw [← map_mul (PresentedMonoid.mk (signedStructureRel r)) u v, signedPMR_mk, signedPMR_mk,
          signedPMR_mk, FreeMonoid.toList_mul, listExtendR_append_left]
  have h3 : ∀ a : PresentedMonoid (signedStructureRel r), ybeRight (signedPMR hr hb) 1 a = a := by
    intro a
    induction a using PresentedMonoid.inductionOn with
    | h u =>
        change (signedPMR hr hb (PresentedMonoid.mk _ u, PresentedMonoid.mk _ 1)).2 = _
        rw [signedPMR_mk, FreeMonoid.toList_one, listExtendR_nil_right, FreeMonoid.ofList_toList]
  have h4 : ∀ a b c : PresentedMonoid (signedStructureRel r),
      ybeRight (signedPMR hr hb) (b * c) a =
        ybeRight (signedPMR hr hb) c (ybeRight (signedPMR hr hb) b a) := by
    intro a b c
    induction a, b, c using PresentedMonoid.inductionOn₃ with
    | h u v w =>
        simp only [ybeRight_apply]
        rw [← map_mul (PresentedMonoid.mk (signedStructureRel r)) v w, signedPMR_mk, signedPMR_mk,
          signedPMR_mk, FreeMonoid.toList_mul, listExtendR_append_right]
  have h5 : ∀ a b c : PresentedMonoid (signedStructureRel r),
      ybeLeft (signedPMR hr hb) a (b * c) =
        ybeLeft (signedPMR hr hb) a b *
          ybeLeft (signedPMR hr hb) (ybeRight (signedPMR hr hb) b a) c := by
    intro a b c
    induction a, b, c using PresentedMonoid.inductionOn₃ with
    | h u v w =>
        simp only [ybeLeft_apply, ybeRight_apply]
        rw [← map_mul (PresentedMonoid.mk (signedStructureRel r)) v w, signedPMR_mk, signedPMR_mk,
          signedPMR_mk, FreeMonoid.toList_mul, listExtendR_append_right, FreeMonoid.ofList_append,
          map_mul]
  have h6 : ∀ a b c : PresentedMonoid (signedStructureRel r),
      ybeRight (signedPMR hr hb) c (a * b) =
        ybeRight (signedPMR hr hb) (ybeLeft (signedPMR hr hb) b c) a *
          ybeRight (signedPMR hr hb) c b := by
    intro a b c
    induction a, b, c using PresentedMonoid.inductionOn₃ with
    | h u v w =>
        simp only [ybeLeft_apply, ybeRight_apply]
        rw [← map_mul (PresentedMonoid.mk (signedStructureRel r)) u v, signedPMR_mk, signedPMR_mk,
          signedPMR_mk, FreeMonoid.toList_mul, listExtendR_append_left, FreeMonoid.ofList_append,
          map_mul]
  have hL : ∀ a b : StructureGroup r,
      ybeLeft (structureGroupR hr hb) a b = e.symm (ybeLeft (signedPMR hr hb) (e a) (e b)) :=
    fun _ _ ↦ rfl
  have hR : ∀ a b : StructureGroup r,
      ybeRight (structureGroupR hr hb) b a = e.symm (ybeRight (signedPMR hr hb) (e b) (e a)) :=
    fun _ _ ↦ rfl
  refine ⟨fun b ↦ ?_, fun a b c ↦ ?_, fun a ↦ ?_, fun a b c ↦ ?_,
      fun a b c ↦ ?_, fun a b c ↦ ?_, fun a b ↦ ?_⟩
  · simp only [hL, map_one, h1, MulEquiv.symm_apply_apply]
  · simp only [hL, map_mul, h2, MulEquiv.apply_symm_apply]
  · simp only [hR, map_one, h3, MulEquiv.symm_apply_apply]
  · simp only [hR, map_mul, h4, MulEquiv.apply_symm_apply]
  · simp only [hL, hR, map_mul, h5, MulEquiv.apply_symm_apply]
  · simp only [hL, hR, map_mul, h6, MulEquiv.apply_symm_apply]
  · simp only [hL, hR, ybeLeft_apply, ybeRight_apply, signedPMR_mul_eq, ← map_mul,
      MulEquiv.symm_apply_apply]

/-- Uniqueness in Lu--Yan--Zhu (2000, Theorem 4): `structureGroupR hr hb` is the unique braiding
on $G(X, r)$ extending $r$ on generators. -/
theorem structureGroupR_unique {r : X × X → X × X} (hr : IsNondegenerateYBESolution r)
    (hb : Function.Bijective r)
    {s : StructureGroup r × StructureGroup r → StructureGroup r × StructureGroup r}
    (hs : IsBraiding s)
    (hext : ∀ a b : X,
      s (StructureGroup.of r a, StructureGroup.of r b) =
        (StructureGroup.of r (ybeLeft r a b), StructureGroup.of r (ybeRight r b a))) :
    s = structureGroupR hr hb := by
  let r₀ := structureGroupR hr hb
  have hr₀ : IsBraiding r₀ := isBraiding_structureGroupR hr hb
  have hext₀ : ∀ a b : X, r₀ (StructureGroup.of r a, StructureGroup.of r b) =
      (StructureGroup.of r (ybeLeft r a b), StructureGroup.of r (ybeRight r b a)) :=
    structureGroupR_of hr hb
  have hQ : ∀ h : StructureGroup r, ∃ f : Equiv.Perm X,
      ∀ a : X, ybeRight s h (StructureGroup.of r a) = StructureGroup.of r (f a) ∧
        ybeRight r₀ h (StructureGroup.of r a) = StructureGroup.of r (f a) := by
    intro h
    have hmem : h ∈ Subgroup.closure (Set.range (StructureGroup.of r)) := by
      rw [StructureGroup.closure_range_of r]
      exact Subgroup.mem_top h
    induction hmem using Subgroup.closure_induction with
    | mem _ hx =>
        rcases hx with ⟨b, rfl⟩
        refine ⟨Equiv.ofBijective _ (hr.2.2 b), fun a ↦ ⟨?_, ?_⟩⟩
        · exact congrArg Prod.snd (hext a b)
        · exact congrArg Prod.snd (hext₀ a b)
    | one =>
        exact ⟨1, fun a ↦ ⟨hs.ybeRight_one_right _, hr₀.ybeRight_one_right _⟩⟩
    | mul _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨f₁, hf₁⟩
        rcases ih₂ with ⟨f₂, hf₂⟩
        refine ⟨f₁.trans f₂, fun a ↦ ⟨?_, ?_⟩⟩
        · rw [hs.ybeRight_mul_right, (hf₁ a).1, (hf₂ _).1]; rfl
        · rw [hr₀.ybeRight_mul_right, (hf₁ a).2, (hf₂ _).2]; rfl
    | inv h _ ih =>
        rcases ih with ⟨f, hf⟩
        refine ⟨f.symm, fun a ↦ ⟨?_, ?_⟩⟩
        · apply (hs.bijective_ybeRight h).1
          rw [hs.ybeRight_ybeRight_inv, (hf (f.symm a)).1, f.apply_symm_apply]
        · apply (hr₀.bijective_ybeRight h).1
          rw [hr₀.ybeRight_ybeRight_inv, (hf (f.symm a)).2, f.apply_symm_apply]
  have hof : ∀ (a : X) (h : StructureGroup r),
      s (StructureGroup.of r a, h) = r₀ (StructureGroup.of r a, h) := by
    intro a h
    obtain ⟨f, hf⟩ := hQ h
    have hR : ybeRight s h (StructureGroup.of r a) = ybeRight r₀ h (StructureGroup.of r a) :=
      (hf a).1.trans (hf a).2.symm
    have hL : ybeLeft s (StructureGroup.of r a) h = ybeLeft r₀ (StructureGroup.of r a) h := by
      apply mul_right_cancel (b := ybeRight s h (StructureGroup.of r a))
      rw [hs.ybeLeft_mul_ybeRight, hR, hr₀.ybeLeft_mul_ybeRight]
    exact Prod.ext hL hR
  have hP : ∀ g h : StructureGroup r, s (g, h) = r₀ (g, h) := by
    intro g
    have hmem : g ∈ Subgroup.closure (Set.range (StructureGroup.of r)) := by
      rw [StructureGroup.closure_range_of r]
      exact Subgroup.mem_top g
    induction hmem using Subgroup.closure_induction with
    | mem _ hx => rcases hx with ⟨a, rfl⟩; exact hof a
    | one => intro h; rw [hs.map_one_left, hr₀.map_one_left]
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
        intro h
        have hm := hs.2.2.2.2.1 g₁ g₂ h
        have hm₀ := hr₀.2.2.2.2.1 g₁ g₂ h
        simp only [hm, hm₀, ih₂ h, ih₁]
    | inv g _ ih =>
        intro h
        have hL : ybeLeft s g⁻¹ h = ybeLeft r₀ g⁻¹ h := by
          apply (hs.bijective_ybeLeft g).1
          calc ybeLeft s g (ybeLeft s g⁻¹ h)
              = h := hs.ybeLeft_ybeLeft_inv g h
            _ = ybeLeft r₀ g (ybeLeft r₀ g⁻¹ h) := (hr₀.ybeLeft_ybeLeft_inv g h).symm
            _ = ybeLeft s g (ybeLeft r₀ g⁻¹ h) :=
                (congrArg Prod.fst (ih (ybeLeft r₀ g⁻¹ h))).symm
        have hR : ybeRight s h g⁻¹ = ybeRight r₀ h g⁻¹ := by
          apply mul_left_cancel (a := ybeLeft s g⁻¹ h)
          rw [hs.ybeLeft_mul_ybeRight, hL, hr₀.ybeLeft_mul_ybeRight]
        exact Prod.ext hL hR
  exact funext fun ⟨g, h⟩ ↦ hP g h

end StructureGroup

/-! ### Section 3: Non-Injectivity Witness for $G(X, r)$ -/

section Witnesses

variable {X : Type*}

/-- Separation witness: on `Fin 2` with the bijective non-degenerate permutation solution
$(a, b) \mapsto (\mathrm{swap}(b), a)$, the structure group $G(X, r)$ is nontrivial and carries its
Lu--Yan--Zhu braiding, yet `StructureGroup.of r` fails injectivity (`of 0 = of 1`). -/
theorem exists_nontrivial_structureGroup_not_injective_of :
    ∃ (X : Type) (_ : Nontrivial X) (r : X × X → X × X)
      (hr : IsNondegenerateYBESolution r) (hb : Function.Bijective r),
      Nontrivial (StructureGroup r) ∧
      ¬ Function.Injective (StructureGroup.of r) ∧
      IsBraiding (structureGroupR hr hb) := by
  let σ := Equiv.swap (0 : Fin 2) 1
  let r : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun p ↦ (σ p.2, p.1)
  have hybe : IsYBESolution r := by
    rw [isYBESolution_iff_forall]
    intro a b c
    rfl
  have hr : IsNondegenerateYBESolution r :=
    ⟨hybe, fun _ ↦ σ.bijective, fun _ ↦ Function.bijective_id⟩
  have hb : Function.Bijective r := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun p ↦ (p.2, σ p.1), ?_, ?_⟩
    · rintro ⟨a, b⟩; exact Prod.ext rfl (σ.symm_apply_apply b)
    · rintro ⟨a, b⟩; exact Prod.ext (σ.apply_symm_apply a) rfl
  let φ : StructureGroup r →* Multiplicative ℤ :=
    StructureGroup.toGroup (r := r) (fun _ ↦ Multiplicative.ofAdd (1 : ℤ)) fun _ _ ↦ rfl
  have hnt : Nontrivial (StructureGroup r) := by
    refine ⟨⟨StructureGroup.of r 0, 1, fun h ↦ ?_⟩⟩
    have himg := congrArg φ h
    simp only [φ, StructureGroup.toGroup_of, map_one] at himg
    exact absurd himg (by decide)
  have h01 : StructureGroup.of r 0 = StructureGroup.of r 1 := by
    have hrel := StructureGroup.of_mul_of_eq r 0 0
    have h00 : (r (0, 0)).1 = 1 ∧ (r (0, 0)).2 = 0 := ⟨by decide, rfl⟩
    rw [h00.1, h00.2] at hrel
    exact mul_right_cancel hrel
  exact ⟨Fin 2, inferInstance, r, hr, hb, hnt, fun hinj ↦ absurd (hinj h01) (by decide),
    isBraiding_structureGroupR hr hb⟩

end Witnesses

end YangBaxter
