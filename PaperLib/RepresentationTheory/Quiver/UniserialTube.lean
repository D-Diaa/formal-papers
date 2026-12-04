module

public import PaperLib.RepresentationTheory.Quiver.CyclicTube

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Uniserial Structure of Nilpotent Cyclic-Quiver Tubes

Endomorphism locality, simple objects, and the classification of indecomposables in the rank-`r`
tube category `TubeCat k r` ($r \ge 1$) over an arbitrary field $k$:

1. **Locality of endomorphism rings and indecomposability**: top-coordinate evaluation character
   `tubeTopEval : End (tubeIndec k r a b) →+* k` ($a \le b$), nilpotency of its kernel
   (`isNilpotent_of_tubeTopEval_eq_zero`), locality of `End (tubeIndec k r a b)`, indecomposability
   of `tubeIndec k r a b`, and the ring isomorphism `endTubeIndecSelfRingEquiv :
   End (tubeIndec k r a a) ≃+* k`.
2. **Simples and nonzero vertex detection**: characterization of zero objects in `TubeCat k r`
   (`isZero_tubeCat_iff_forall_subsingleton`), simplicity of `tubeIndec k r a a`, simple
   subobjects of nonzero objects (`exists_simple_mono_of_not_isZero`), and classification of
   simple objects (`exists_iso_tubeIndec_self_of_simple`).
3. **Indecomposable classification**: every indecomposable object in `TubeCat k r` is isomorphic
   to `tubeIndec k r a b` for some integers $a \le b$ (`exists_iso_tubeIndec_of_indecomposable`).

## Main declarations

* `RepresentationTheory.Quiver.tubeTopEval`, `RepresentationTheory.Quiver.tubeTopEval_apply`,
  `RepresentationTheory.Quiver.isNilpotent_of_tubeTopEval_eq_zero`,
  `RepresentationTheory.Quiver.isUnit_of_tubeTopEval_ne_zero`,
  `RepresentationTheory.Quiver.isIso_of_tubeTopEval_ne_zero`,
  `RepresentationTheory.Quiver.isLocalRing_end_tubeIndec`,
  `RepresentationTheory.Quiver.indecomposable_tubeIndec`,
  `RepresentationTheory.Quiver.endTubeIndecSelfRingEquiv`: locality of endomorphism rings and
  indecomposability of `tubeIndec`.
* `RepresentationTheory.Quiver.isZero_tubeCat_iff_forall_subsingleton`,
  `RepresentationTheory.Quiver.exists_nontrivial_vertex_of_not_isZero`,
  `RepresentationTheory.Quiver.simple_tubeIndec_self`,
  `RepresentationTheory.Quiver.exists_simple_mono_of_not_isZero`,
  `RepresentationTheory.Quiver.exists_iso_tubeIndec_self_of_simple`: simple objects in `TubeCat`.
* `RepresentationTheory.Quiver.exists_iso_tubeIndec_of_indecomposable`: uniserial classification of
  all indecomposables in `TubeCat k r`.

## Source correspondence

* C. M. Ringel, *Tame Algebras and Integral Quadratic Forms*, Lecture Notes in Math. **1099**,
  Springer (1984), §3.1.
* D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative Algebras*,
  Vol. 2: *Tubes and Concealed Algebras of Euclidean Type*, LMS Student Texts **71**,
  Cambridge Univ. Press (2007), Ch. X (§X.1–X.2).
-/

public section

namespace RepresentationTheory.Quiver

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.QuiverRep
open scoped BigOperators ZeroObject ModuleCat

universe u

/-! ### 1. Locality of Endomorphism Rings and Indecomposability of `tubeIndec` -/

section EndomorphismLocality

/-- Top-coordinate evaluation character `End(M_a^b) →+* k` for $a \le b$. -/
@[expose] noncomputable def tubeTopEval {k : Type u} [Field k] {r : ℕ} {a b : ℤ} (hab : a ≤ b) :
    End (tubeIndec k r a b) →+* k where
  toFun f :=
    ((f.asHom.hom.app ((Paths.of _).obj (cyclicVertex r b))).hom
      (tubeBasis k r a b ⟨hab, le_refl b⟩))
      ⟨b, mem_tubeSupport_iff.mpr ⟨⟨hab, le_refl b⟩, rfl⟩⟩
  map_one' := by
    change tubeBasis k r a b ⟨hab, le_refl b⟩
      ⟨b, mem_tubeSupport_iff.mpr ⟨⟨hab, le_refl b⟩, rfl⟩⟩ = 1
    rw [tubeBasis_apply, ite_eq_left_iff.mpr (by intro h; exact absurd rfl h)]
  map_mul' f g := by
    change ((f.asHom.hom.app _).hom
      ((g.asHom.hom.app _).hom (tubeBasis k r a b ⟨hab, le_refl b⟩))) _ = _
    classical
    let z : tubeSpace k r a b (cyclicVertex r b) :=
      (g.asHom.hom.app ((Paths.of _).obj (cyclicVertex r b))).hom
        (tubeBasis k r a b ⟨hab, le_refl b⟩)
    have hz : z = ∑ m : ↥(tubeSupport r a b (cyclicVertex r b)), z m • Pi.single m (1 : k) := by
      ext q; simp [Finset.sum_apply, Pi.single_apply]
    let bElt : ↥(tubeSupport r a b (cyclicVertex r b)) :=
      ⟨b, mem_tubeSupport_iff.mpr ⟨⟨hab, le_refl b⟩, rfl⟩⟩
    let flin : tubeSpace k r a b (cyclicVertex r b) →ₗ[k] tubeSpace k r a b (cyclicVertex r b) :=
      (f.asHom.hom.app ((Paths.of _).obj (cyclicVertex r b))).hom
    change (flin z) bElt = (flin (tubeBasis k r a b ⟨hab, le_refl b⟩)) bElt * z bElt
    have hflin : flin z =
        ∑ m : ↥(tubeSupport r a b (cyclicVertex r b)), z m • flin (Pi.single m (1 : k)) := by
      conv_lhs => rw [hz]
      exact (map_sum flin _ _).trans (Finset.sum_congr rfl fun m _ ↦ flin.map_smul _ _)
    rw [hflin, Finset.sum_apply, Finset.sum_eq_single bElt]
    · simp only [Pi.smul_apply, smul_eq_mul]
      have hbeq : Pi.single (M := fun _ ↦ k) bElt (1 : k) =
          tubeBasis k r a b ⟨hab, le_refl b⟩ := by
        funext q; rw [tubeBasis_apply]
        by_cases hq : q = bElt
        · subst hq; simp [bElt]
        · rw [Pi.single_eq_of_ne hq, ite_eq_right_iff.mpr (fun hv ↦ absurd (Subtype.ext hv) hq)]
      rw [hbeq, mul_comm]
    · intro m _ hmb
      simp only [Pi.smul_apply, smul_eq_mul]
      have hm := mem_tubeSupport_iff.mp m.2
      have hlt : m.1 < b := lt_of_le_of_ne hm.1.2 (fun heq ↦ hmb (Subtype.ext heq))
      let p_m : _root_.Quiver.Path (cyclicVertex r b) (cyclicVertex r b) :=
        cyclicPathOfLength (cyclicVertex r b) (b - m.1).toNat (cyclicVertex r b) (by
          have hmb' : ((b - m.1).toNat : ℤ) = b - m.1 := Int.toNat_of_nonneg (sub_nonneg.mpr hm.1.2)
          have hmv : (m.1 : ZMod r) = (b : ZMod r) := congrArg CyclicQuiver.val hm.2
          have hcast : (((b - m.1).toNat : ℕ) : ZMod r) = ((b - m.1 : ℤ) : ZMod r) := by
            rw [← Int.cast_natCast, hmb']
          rw [cyclicVertex_val, hcast]; push_cast; rw [hmv]; ring)
      have hsingle : Pi.single (M := fun _ ↦ k) m (1 : k) =
          ((tubeIndecRep k r a b).map p_m).hom (tubeBasis k r a b ⟨hab, le_refl b⟩) := by
        funext q
        have happ := tubeIndecRep_map_apply p_m (tubeBasis k r a b ⟨hab, le_refl b⟩) q
          (k := k) (r := r) (a := a) (b := b)
        change _ = (((tubeIndecRep k r a b).map p_m).hom _) q; rw [happ]
        have hlen : p_m.length = (b - m.1).toNat := length_cyclicPathOfLength _ _ _ _
        by_cases hqm : q = m
        · subst hqm
          split_ifs with hqb
          · rw [Pi.single_eq_same, tubeBasis_apply,
              ite_eq_left_iff.mpr (by intro h'; exfalso; apply h'; dsimp; omega)]
          · exfalso; omega
        · rw [Pi.single_eq_of_ne hqm]; split_ifs with hqb
          · rw [tubeBasis_apply, ite_eq_right_iff.mpr
              (fun heq ↦ absurd (Subtype.ext (by dsimp at heq; omega)) hqm)]
          · rfl
      rw [hsingle]
      let ub : Paths (CyclicQuiver r) := (Paths.of _).obj (cyclicVertex r b)
      let p_m' : ub ⟶ ub := p_m
      have hnat := ConcreteCategory.congr_hom (f.asHom.hom.naturality p_m')
        (tubeBasis k r a b ⟨hab, le_refl b⟩)
      change flin (((tubeIndecRep k r a b).map p_m).hom (tubeBasis k r a b ⟨hab, le_refl b⟩)) =
        ((tubeIndecRep k r a b).map p_m).hom (flin (tubeBasis k r a b ⟨hab, le_refl b⟩)) at hnat
      rw [hnat]
      have hb_app := tubeIndecRep_map_apply p_m
        (flin (tubeBasis k r a b ⟨hab, le_refl b⟩)) bElt (k := k) (r := r) (a := a) (b := b)
      have hlen : p_m.length = (b - m.1).toNat := length_cyclicPathOfLength _ _ _ _
      change z m * (((tubeIndecRep k r a b).map p_m).hom _) bElt = 0
      rw [hb_app]; split_ifs with h
      · exfalso; dsimp [bElt] at h; omega
      · exact mul_zero _
    · simp
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluation formula for `tubeTopEval`. -/
theorem tubeTopEval_apply {k : Type u} [Field k] {r : ℕ} {a b : ℤ} (hab : a ≤ b)
    (f : End (tubeIndec k r a b)) :
    tubeTopEval hab f =
      ((f.asHom.hom.app ((Paths.of _).obj (cyclicVertex r b))).hom
        (tubeBasis k r a b ⟨hab, le_refl b⟩))
        ⟨b, mem_tubeSupport_iff.mpr ⟨⟨hab, le_refl b⟩, rfl⟩⟩ := rfl

private theorem tubeTopEval_eq_zero_basis_le {k : Type u} [Field k] {r : ℕ} {a b : ℤ}
    (hab : a ≤ b) {f : End (tubeIndec k r a b)} (hf : tubeTopEval hab f = 0)
    {m : ℤ} (hm : a ≤ m ∧ m ≤ b) :
    ((f.asHom.hom.app ((Paths.of _).obj (cyclicVertex r m))).hom (tubeBasis k r a b hm))
      ⟨m, mem_tubeSupport_iff.mpr ⟨hm, rfl⟩⟩ = 0 := by
  let ub : Paths (CyclicQuiver r) := (Paths.of _).obj (cyclicVertex r b)
  let um : Paths (CyclicQuiver r) := (Paths.of _).obj (cyclicVertex r m)
  let pm : ub ⟶ um := cyclicIntPath r hm.2
  have hnat := ConcreteCategory.congr_hom (f.asHom.hom.naturality pm)
    (tubeBasis k r a b ⟨hab, le_refl b⟩)
  change (f.asHom.hom.app um).hom
      (((tubeIndecRep k r a b).map (cyclicIntPath r hm.2)).hom
        (tubeBasis k r a b ⟨hab, le_refl b⟩)) =
    ((tubeIndecRep k r a b).map (cyclicIntPath r hm.2)).hom
      ((f.asHom.hom.app ub).hom (tubeBasis k r a b ⟨hab, le_refl b⟩)) at hnat
  rw [tubeIndecRep_map_cyclicIntPath_basis hm.1 hm.2 (le_refl b)] at hnat
  have hev := congrFun hnat ⟨m, mem_tubeSupport_iff.mpr ⟨hm, rfl⟩⟩
  have happ := tubeIndecRep_map_apply (cyclicIntPath r hm.2)
    ((f.asHom.hom.app ub).hom (tubeBasis k r a b ⟨hab, le_refl b⟩))
    ⟨m, mem_tubeSupport_iff.mpr ⟨hm, rfl⟩⟩ (k := k) (r := r) (a := a) (b := b)
  change _ = (((tubeIndecRep k r a b).map (cyclicIntPath r hm.2)).hom
    ((f.asHom.hom.app ub).hom (tubeBasis k r a b ⟨hab, le_refl b⟩)))
      ⟨m, mem_tubeSupport_iff.mpr ⟨hm, rfl⟩⟩ at hev
  rw [happ] at hev
  have hlen := length_cyclicIntPath r hm.2
  revert hev; split_ifs with hle
  · intro hev
    refine hev.trans (Eq.trans ?_ hf)
    exact congrArg _ (Subtype.ext (by dsimp; omega))
  · exfalso; dsimp at hle; omega

private lemma tubeIndec_hom_app_single_apply {k : Type u} [Field k] {r : ℕ} {a b : ℤ}
    (g : tubeIndec k r a b ⟶ tubeIndec k r a b) {v : CyclicQuiver r}
    (j q : ↥(tubeSupport r a b v)) :
    ((g.hom.app ((Paths.of (CyclicQuiver r)).obj v)).hom
        (Pi.single (M := fun _ ↦ k) j (1 : k))) q =
      ((g.hom.app ((Paths.of (CyclicQuiver r)).obj (cyclicVertex r j.1))).hom
        (tubeBasis k r a b (mem_tubeSupport_iff.mp j.2).1))
        ⟨q.1, mem_tubeSupport_iff.mpr ⟨(mem_tubeSupport_iff.mp q.2).1,
          (mem_tubeSupport_iff.mp q.2).2.trans (mem_tubeSupport_iff.mp j.2).2.symm⟩⟩ := by
  obtain ⟨hm, hv⟩ := mem_tubeSupport_iff.mp j.2
  have haux : ∀ (w : CyclicQuiver r) (hw : cyclicVertex r j.1 = w)
      (j' q' : ↥(tubeSupport r a b w)) (_ : j'.1 = j.1),
      ((g.hom.app ((Paths.of (CyclicQuiver r)).obj w)).hom
          (Pi.single (M := fun _ ↦ k) j' (1 : k))) q' =
        ((g.hom.app ((Paths.of (CyclicQuiver r)).obj (cyclicVertex r j.1))).hom
          (tubeBasis k r a b hm))
          ⟨q'.1, mem_tubeSupport_iff.mpr ⟨(mem_tubeSupport_iff.mp q'.2).1,
            (mem_tubeSupport_iff.mp q'.2).2.trans hw.symm⟩⟩ := by
    intro w hw j' q' hj'; subst hw
    have hjeq : Pi.single (M := fun _ ↦ k) j' (1 : k) = tubeBasis k r a b hm := by
      funext t; rw [tubeBasis_apply]
      by_cases htj : t = j'
      · subst htj; simp [hj']
      · rw [Pi.single_eq_of_ne htj,
          ite_eq_right_iff.mpr (fun ht ↦ absurd (Subtype.ext (ht.trans hj'.symm)) htj)]
    exact congrFun (congrArg (g.hom.app ((Paths.of (CyclicQuiver r)).obj _)).hom hjeq) q'
  exact haux v hv j q rfl

/-- Any endomorphism `f` of `tubeIndec k r a b` ($a \le b$) with `tubeTopEval hab f = 0` sends
every coordinate `e_m` into the span of strictly lower coordinates `e_j` ($j < m$), hence is
nilpotent. -/
theorem isNilpotent_of_tubeTopEval_eq_zero {k : Type u} [Field k] {r : ℕ} {a b : ℤ}
    (hab : a ≤ b) {f : End (tubeIndec k r a b)} (hf : tubeTopEval hab f = 0) :
    IsNilpotent f := by
  have hlower : ∀ (g : End (tubeIndec k r a b)), tubeTopEval hab g = 0 →
      ∀ (m : ℤ) (hm : a ≤ m ∧ m ≤ b) (q : ↥(tubeSupport r a b (cyclicVertex r m))),
        m ≤ q.1 →
          ((g.asHom.hom.app ((Paths.of _).obj (cyclicVertex r m))).hom
            (tubeBasis k r a b hm)) q = 0 := by
    intro g hg m hm q hmq
    by_cases hqm : q.1 = m
    · have hqeq : q = ⟨m, mem_tubeSupport_iff.mpr ⟨hm, rfl⟩⟩ := Subtype.ext hqm
      rw [hqeq]; exact tubeTopEval_eq_zero_basis_le hab hg hm
    · have hlt : m < q.1 := lt_of_le_of_ne hmq (Ne.symm hqm)
      have hqb := (mem_tubeSupport_iff.mp q.2).1.2
      let ub : Paths (CyclicQuiver r) := (Paths.of _).obj (cyclicVertex r b)
      let um : Paths (CyclicQuiver r) := (Paths.of _).obj (cyclicVertex r m)
      let p : _root_.Quiver.Path (cyclicVertex r b) (cyclicVertex r m) := cyclicIntPath r hm.2
      let pm : ub ⟶ um := p
      have hnat := ConcreteCategory.congr_hom (g.asHom.hom.naturality pm)
        (tubeBasis k r a b ⟨hab, le_refl b⟩)
      change (g.asHom.hom.app um).hom (((tubeIndecRep k r a b).map p).hom _) =
        ((tubeIndecRep k r a b).map p).hom ((g.asHom.hom.app ub).hom _) at hnat
      rw [tubeIndecRep_map_cyclicIntPath_basis hm.1 hm.2 (le_refl b)] at hnat
      have hev := congrFun hnat q
      have happ := tubeIndecRep_map_apply p
        ((g.asHom.hom.app ub).hom (tubeBasis k r a b ⟨hab, le_refl b⟩)) q
        (k := k) (r := r) (a := a) (b := b)
      change _ = (((tubeIndecRep k r a b).map p).hom
        ((g.asHom.hom.app ub).hom (tubeBasis k r a b ⟨hab, le_refl b⟩))) q at hev
      rw [happ] at hev
      have hlen := length_cyclicIntPath r hm.2
      revert hev; split_ifs with h
      · exfalso; dsimp [p] at h; omega
      · exact id
  have hpow : ∀ n : ℕ, ∀ (m : ℤ) (hm : a ≤ m ∧ m ≤ b)
      (q : ↥(tubeSupport r a b (cyclicVertex r m))),
        m - (n : ℤ) < q.1 →
          (((f ^ n).asHom.hom.app ((Paths.of _).obj (cyclicVertex r m))).hom
            (tubeBasis k r a b hm)) q = 0 := by
    intro n; induction n with
    | zero =>
      intro m hm q hq
      have hq' : m + 1 ≤ q.1 := by simp at hq; omega
      rw [pow_zero]
      change (tubeBasis k r a b hm : tubeSpace k r a b (cyclicVertex r m)) q = 0
      rw [tubeBasis_apply, ite_eq_right_iff.mpr (by omega)]
    | succ n ih =>
      intro m hm q hq; rw [pow_succ]
      let um : Paths (CyclicQuiver r) := (Paths.of _).obj (cyclicVertex r m)
      let fn_lin : tubeSpace k r a b (cyclicVertex r m) →ₗ[k]
          tubeSpace k r a b (cyclicVertex r m) := ((f ^ n).asHom.hom.app um).hom
      let f_lin : tubeSpace k r a b (cyclicVertex r m) →ₗ[k]
          tubeSpace k r a b (cyclicVertex r m) := (f.asHom.hom.app um).hom
      change fn_lin (f_lin (tubeBasis k r a b hm)) q = 0
      let z : tubeSpace k r a b (cyclicVertex r m) := f_lin (tubeBasis k r a b hm)
      have hz : z = ∑ j : ↥(tubeSupport r a b (cyclicVertex r m)), z j • Pi.single j (1 : k) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      change (fn_lin z) q = 0
      have hfn_z : fn_lin z =
          ∑ j : ↥(tubeSupport r a b (cyclicVertex r m)), z j • fn_lin (Pi.single j (1 : k)) := by
        conv_lhs => rw [hz]
        exact (map_sum fn_lin _ _).trans (Finset.sum_congr rfl fun j _ ↦ fn_lin.map_smul _ _)
      rw [hfn_z, Finset.sum_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      have hj := mem_tubeSupport_iff.mp j.2
      by_cases hjm : m ≤ j.1
      · have hz0 : z j = 0 := hlower f hf m hm j hjm
        rw [hz0, zero_mul]
      · change z j * (((f ^ n).asHom.hom.app ((Paths.of (CyclicQuiver r)).obj
            (cyclicVertex r m))).hom (Pi.single (M := fun _ ↦ k) j (1 : k))) q = 0
        exact (congrArg (z j * ·) ((tubeIndec_hom_app_single_apply ((f ^ n).asHom) j q).trans
          (ih j.1 hj.1 _ (by push_cast at hq; dsimp; omega)))).trans (mul_zero _)
  refine ⟨(b - a + 1).toNat, ?_⟩
  apply End.ext; apply ObjectProperty.hom_ext; apply NatTrans.ext; funext v
  apply ModuleCat.hom_ext; ext (x : tubeSpace k r a b v); funext q
  let N := (b - a + 1).toNat
  let v₀ : CyclicQuiver r := v
  let fN_lin : tubeSpace k r a b v₀ →ₗ[k] tubeSpace k r a b v₀ :=
    ((f ^ N).asHom.hom.app ((Paths.of (CyclicQuiver r)).obj v₀)).hom
  have hx : (x : tubeSpace k r a b v₀) =
      ∑ m : ↥(tubeSupport r a b v₀), x m • Pi.single m (1 : k) := by
    ext t; simp [Finset.sum_apply, Pi.single_apply]
  change (fN_lin x) q = 0
  have hfN_x : fN_lin x =
      ∑ m : ↥(tubeSupport r a b v₀), x m • fN_lin (Pi.single m (1 : k)) := by
    conv_lhs => rw [hx]
    exact (map_sum fN_lin _ _).trans (Finset.sum_congr rfl fun m _ ↦ fN_lin.map_smul _ _)
  rw [hfN_x, Finset.sum_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have hm := mem_tubeSupport_iff.mp m.2
  have hqa := (mem_tubeSupport_iff.mp q.2).1.1
  change x m * (((f ^ N).asHom.hom.app ((Paths.of (CyclicQuiver r)).obj v₀)).hom
      (Pi.single (M := fun _ ↦ k) m (1 : k))) q = 0
  exact (congrArg (x m * ·) ((tubeIndec_hom_app_single_apply ((f ^ N).asHom) m q).trans
    (hpow N m.1 hm.1 _ (by change m.1 - ↑(b - a + 1).toNat < q.1; omega)))).trans (mul_zero _)

/-- Any endomorphism of `tubeIndec k r a b` ($a \le b$) with nonzero top evaluation is a unit in
`End (tubeIndec k r a b)`. -/
theorem isUnit_of_tubeTopEval_ne_zero {k : Type u} [Field k] {r : ℕ} {a b : ℤ}
    (hab : a ≤ b) {f : End (tubeIndec k r a b)} (hf : tubeTopEval hab f ≠ 0) :
    IsUnit f := by
  let c : k := tubeTopEval hab f
  let g : End (tubeIndec k r a b) := 1 - End.of (c⁻¹ • f.asHom)
  have hg0 : tubeTopEval hab g = 0 := by
    simp only [g, map_sub, map_one]
    have hsm : tubeTopEval hab (End.of (c⁻¹ • f.asHom)) = c⁻¹ * c := by
      change c⁻¹ • c = c⁻¹ * c; exact smul_eq_mul c⁻¹ c
    rw [hsm, inv_mul_cancel₀ hf, sub_self]
  have h1g : IsUnit (1 - g) := (isNilpotent_of_tubeTopEval_eq_zero hab hg0).isUnit_one_sub
  have hcg : 1 - g = End.of (c⁻¹ • f.asHom) := by simp [g]
  rw [hcg] at h1g; rcases h1g with ⟨u, hu⟩
  let u_inv : End (tubeIndec k r a b) := ↑(u⁻¹)
  refine isUnit_iff_exists.mpr ⟨End.of (c⁻¹ • u_inv.asHom), ?_, ?_⟩
  · have hcomm : f * End.of (c⁻¹ • u_inv.asHom) = End.of (c⁻¹ • f.asHom) * u_inv := by
      apply End.ext; simp [End.mul_asHom, Linear.smul_comp, Linear.comp_smul]
    rw [hcomm, ← hu]; exact Units.mul_inv u
  · have hcomm : End.of (c⁻¹ • u_inv.asHom) * f = u_inv * End.of (c⁻¹ • f.asHom) := by
      apply End.ext; simp [End.mul_asHom, Linear.smul_comp, Linear.comp_smul]
    rw [hcomm, ← hu]; exact Units.inv_mul u

/-- Any endomorphism morphism `f : M_a^b ⟶ M_a^b` ($a \le b$) with nonzero top evaluation is an
isomorphism in `TubeCat k r`. -/
theorem isIso_of_tubeTopEval_ne_zero {k : Type u} [Field k] {r : ℕ} {a b : ℤ}
    (hab : a ≤ b) {f : tubeIndec k r a b ⟶ tubeIndec k r a b}
    (hf : tubeTopEval hab (End.of f) ≠ 0) : IsIso f :=
  (isUnit_iff_isIso (End.of f)).mp (isUnit_of_tubeTopEval_ne_zero hab hf)

/-- For $a \le b$, `End (tubeIndec k r a b)` is a local ring. -/
theorem isLocalRing_end_tubeIndec {k : Type u} [Field k] (r : ℕ) {a b : ℤ} (hab : a ≤ b) :
    IsLocalRing (End (tubeIndec k r a b)) := by
  have : Nontrivial (End (tubeIndec k r a b)) :=
    nontrivial_of_ne (1 : End (tubeIndec k r a b)) 0 fun h ↦ (zero_ne_one : (0 : k) ≠ 1) (by
      have h10 := congrArg (tubeTopEval (k := k) (r := r) hab) h; simpa using h10.symm)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦ ?_
  by_cases h : tubeTopEval hab f = 0
  · exact Or.inr (isNilpotent_of_tubeTopEval_eq_zero hab h).isUnit_one_sub
  · exact Or.inl (isUnit_of_tubeTopEval_ne_zero hab h)

/-- For $a \le b$, `tubeIndec k r a b` is indecomposable in `TubeCat k r`. -/
theorem indecomposable_tubeIndec {k : Type u} [Field k] {r : ℕ} {a b : ℤ}
    (hab : a ≤ b) : Indecomposable (tubeIndec k r a b) := by
  let : IsLocalRing (End (tubeIndec k r a b)) := isLocalRing_end_tubeIndec (k := k) r hab
  exact TauCeti.indecomposable_of_isLocalRing_end

/-- For every simple uniserial $M_a^a$, `tubeTopEval (le_refl a)` gives a ring isomorphism
`End (tubeIndec k r a a) ≃+* k`. -/
noncomputable def endTubeIndecSelfRingEquiv (k : Type u) [Field k] (r : ℕ) (a : ℤ) :
    End (tubeIndec k r a a) ≃+* k := by
  refine RingEquiv.ofBijective (tubeTopEval (k := k) (r := r) (le_refl a)) ⟨?_, ?_⟩
  · intro f g hfg
    let f₀ : tubeIndecRep k r a a ⟶ tubeIndecRep k r a a := f.asHom.hom
    let g₀ : tubeIndecRep k r a a ⟶ tubeIndecRep k r a a := g.asHom.hom
    have hf0 := tubeIndecHomLinearEquiv_apply_val (le_refl a) (tubeIndecRep k r a a) f₀
    have hg0 := tubeIndecHomLinearEquiv_apply_val (le_refl a) (tubeIndecRep k r a a) g₀
    have hfg₀ : f₀ = g₀ := by
      apply (tubeIndecHomLinearEquiv (le_refl a) (tubeIndecRep k r a a)).injective
      apply Subtype.ext
      rw [hf0, hg0]
      funext q
      have hm := (mem_tubeSupport_iff.mp q.2).1
      have hq1 : q.1 = a := by omega
      have hq : q = ⟨a, mem_tubeSupport_iff.mpr ⟨⟨le_refl a, le_refl a⟩, rfl⟩⟩ :=
        Subtype.ext hq1
      rw [hq]
      exact hfg
    exact End.ext ((isTubeNilpotent k r).hom_ext hfg₀)
  · intro c
    refine ⟨End.of (c • 𝟙 (tubeIndec k r a a)), ?_⟩
    rw [tubeTopEval_apply]
    change c • tubeBasis k r a a ⟨le_refl a, le_refl a⟩
      ⟨a, mem_tubeSupport_iff.mpr ⟨⟨le_refl a, le_refl a⟩, rfl⟩⟩ = c
    rw [tubeBasis_apply, ite_eq_left_iff.mpr (by intro h; exact absurd rfl h), smul_eq_mul, mul_one]

end EndomorphismLocality

/-! ### 2. Simple Objects and Uniserial Indecomposable Classification -/

section SimplesAndClassification

/-- An object of `TubeCat k r` is zero if and only if every vertex vector space is subsingleton. -/
theorem isZero_tubeCat_iff_forall_subsingleton {k : Type u} [Field k] {r : ℕ}
    (Z : TubeCat k r) :
    IsZero Z ↔ ∀ v : CyclicQuiver r, Subsingleton (Z.obj.obj v) := by
  constructor
  · intro hz v
    have hv : IsZero (Z.obj.obj ((Paths.of (CyclicQuiver r)).obj v)) :=
      (((isTubeNilpotent k r).ι ⋙ (evaluation (Paths (CyclicQuiver r)) (ModuleCat k)).obj
        ((Paths.of (CyclicQuiver r)).obj v)).map_isZero hz)
    refine ⟨fun x y ↦ ?_⟩
    have hid : 𝟙 (Z.obj.obj ((Paths.of (CyclicQuiver r)).obj v)) = 0 := hv.eq_of_src _ _
    exact (ConcreteCategory.congr_hom hid x).trans (ConcreteCategory.congr_hom hid y).symm
  · intro h
    rw [IsZero.iff_id_eq_zero]
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext v
    apply ModuleCat.hom_ext; ext x
    let v₀ : CyclicQuiver r := v
    let : Subsingleton (Z.obj.obj v₀) := h v₀
    exact Subsingleton.elim _ _

/-- Every nonzero object of `TubeCat k r` has a nontrivial vector space at some vertex. -/
theorem exists_nontrivial_vertex_of_not_isZero {k : Type u} [Field k] {r : ℕ}
    {Z : TubeCat k r} (hZ : ¬ IsZero Z) :
    ∃ v : CyclicQuiver r, Nontrivial (Z.obj.obj v) := by
  rw [isZero_tubeCat_iff_forall_subsingleton] at hZ
  push Not at hZ; exact hZ

/-- `tubeIndec k r a a` ($a \in \mathbb{Z}$) is a simple object in `TubeCat k r`. -/
theorem simple_tubeIndec_self {k : Type u} [Field k] {r : ℕ} [NeZero r] (a : ℤ) :
    Simple (tubeIndec k r a a) := by
  refine Simple.mk fun {Z} f _ ↦ ?_
  let : Mono f.hom := (isTubeNilpotent k r).ι.map_mono f
  have hmono_app : ∀ w : Paths (CyclicQuiver r), Mono (f.hom.app w) := fun w ↦
    ((evaluation (Paths (CyclicQuiver r)) (ModuleCat k)).obj w).map_mono f.hom
  have hsum : (∑ v : CyclicQuiver r, Module.finrank k (Z.obj.obj v)) ≤
      ∑ v : CyclicQuiver r, Module.finrank k ((tubeIndec k r a a).obj.obj v) :=
    Finset.sum_le_sum fun v _ ↦ by
      have hm : Function.Injective (f.hom.app ((Paths.of _).obj v)).hom :=
        (ModuleCat.mono_iff_injective _).mp (hmono_app _)
      let : FiniteDimensional k (Z.obj.obj v) := isFinDim_iff.mp Z.property.1 v
      let : FiniteDimensional k ((tubeIndec k r a a).obj.obj v) :=
        isFinDim_iff.mp (tubeIndec k r a a).property.1 v
      exact LinearMap.finrank_le_finrank_of_injective hm
  rw [sum_finrank_tubeIndec] at hsum; norm_num at hsum
  have hnz_a : ¬ IsZero (tubeIndec k r a a) := by rw [isZero_tubeIndec_iff]; omega
  have hdim0 : (∑ v : CyclicQuiver r, Module.finrank k (Z.obj.obj v)) = 0 ∨
      (∑ v : CyclicQuiver r, Module.finrank k (Z.obj.obj v)) = 1 := by omega
  rcases hdim0 with h0 | h1'
  · have hzZ : IsZero Z := (isZero_tubeCat_iff_forall_subsingleton Z).mpr fun v₀ ↦ by
      let : FiniteDimensional k (Z.obj.obj v₀) := isFinDim_iff.mp Z.property.1 v₀
      exact Module.finrank_zero_iff.mp (Finset.sum_eq_zero_iff.mp h0 v₀ (Finset.mem_univ v₀))
    exact ⟨fun _ ↦ absurd (hzZ.of_iso (asIso f).symm) hnz_a,
      fun hne ↦ absurd (hzZ.eq_of_src f 0) hne⟩
  · have hiso_app : ∀ v : Paths (CyclicQuiver r), IsIso (f.hom.app v) := fun v ↦ by
      let v₀ : CyclicQuiver r := v
      let : FiniteDimensional k (Z.obj.obj v) := isFinDim_iff.mp Z.property.1 v₀
      let : FiniteDimensional k ((tubeIndec k r a a).obj.obj v) :=
        isFinDim_iff.mp (tubeIndec k r a a).property.1 v₀
      have hm : Function.Injective (f.hom.app v).hom :=
        (ModuleCat.mono_iff_injective _).mp (hmono_app v)
      have hle : Module.finrank k (Z.obj.obj v₀) ≤
          Module.finrank k ((tubeIndec k r a a).obj.obj v₀) :=
        LinearMap.finrank_le_finrank_of_injective hm
      have hother : ∑ w ∈ Finset.univ.erase v₀, Module.finrank k (Z.obj.obj w) ≤
          ∑ w ∈ Finset.univ.erase v₀, Module.finrank k ((tubeIndec k r a a).obj.obj w) :=
        Finset.sum_le_sum fun w _ ↦ by
          have hmw : Function.Injective (f.hom.app ((Paths.of _).obj w)).hom :=
            (ModuleCat.mono_iff_injective _).mp (hmono_app _)
          let : FiniteDimensional k (Z.obj.obj w) := isFinDim_iff.mp Z.property.1 w
          let : FiniteDimensional k ((tubeIndec k r a a).obj.obj w) :=
            isFinDim_iff.mp (tubeIndec k r a a).property.1 w
          exact LinearMap.finrank_le_finrank_of_injective hmw
      have htot₁ := Finset.add_sum_erase Finset.univ
        (fun w : CyclicQuiver r ↦ Module.finrank k (Z.obj.obj w)) (Finset.mem_univ v₀)
      have htot₂ := Finset.add_sum_erase Finset.univ
        (fun w : CyclicQuiver r ↦ Module.finrank k ((tubeIndec k r a a).obj.obj w))
        (Finset.mem_univ v₀)
      rw [sum_finrank_tubeIndec] at htot₂; norm_num at htot₂
      have heq : Module.finrank k (Z.obj.obj v) =
          Module.finrank k ((tubeIndec k r a a).obj.obj v) := by
        change Module.finrank k (Z.obj.obj v₀) =
          Module.finrank k ((tubeIndec k r a a).obj.obj v₀); omega
      have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hm
      let : Mono (f.hom.app v) := hmono_app v
      let : Epi (f.hom.app v) := (ModuleCat.epi_iff_surjective _).mpr hsurj
      exact isIso_of_mono_of_epi (f.hom.app v)
    let : IsIso ((isTubeNilpotent k r).ι.map f) := NatIso.isIso_of_isIso_app f.hom
    have hiso_f : IsIso f := isIso_of_reflects_iso f (isTubeNilpotent k r).ι
    refine ⟨fun _ h0 ↦ hnz_a ((IsZero.iff_id_eq_zero _).mpr ?_), fun _ ↦ hiso_f⟩
    exact (IsIso.inv_hom_id f).symm.trans ((congrArg (inv f ≫ ·) h0).trans Limits.comp_zero)

private theorem exists_nat_max_of_le {P : ℕ → Prop} {m₀ B : ℕ} (h₀ : P m₀)
    (hB : ∀ m, P m → m ≤ B) : ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
  classical
  let S := (Finset.range (B + 1)).filter P
  have hne : S.Nonempty := ⟨m₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hB m₀ h₀; omega), h₀⟩⟩
  refine ⟨S.max' hne, (Finset.mem_filter.mp (Finset.max'_mem S hne)).2, fun n hn ↦ ?_⟩
  exact Finset.le_max' S n (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hB n hn; omega), hn⟩)

/-- Every nonzero object in `TubeCat k r` admits a simple subobject `tubeIndec k r a a ↪ X`. -/
theorem exists_simple_mono_of_not_isZero {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {X : TubeCat k r} (hX : ¬ IsZero X) :
    ∃ (a : ℤ) (ι : tubeIndec k r a a ⟶ X), Mono ι := by
  obtain ⟨N, hN⟩ := X.property.2
  obtain ⟨v₀, _⟩ := exists_nontrivial_vertex_of_not_isZero hX
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X.obj.obj v₀)
  let P : ℕ → Prop := fun m ↦
    ∃ (u : CyclicQuiver r) (p : _root_.Quiver.Path v₀ u), p.length = m ∧ (X.obj.map p).hom x₀ ≠ 0
  have hP0 : P 0 := ⟨v₀, _root_.Quiver.Path.nil, rfl, by simpa using hx₀⟩
  have hP_bound : ∀ m, P m → m ≤ N := by
    rintro m ⟨u, p, rfl, hp⟩; by_contra hle; apply hp; rw [hN p (by omega)]; rfl
  obtain ⟨_, ⟨u, p, rfl, hy⟩, hm_max⟩ := exists_nat_max_of_le hP0 hP_bound
  let y : X.obj.obj u := (X.obj.map p).hom x₀
  have hkill : ∀ (w : CyclicQuiver r) (e : u ⟶ w), (X.obj.map e.toPath).hom y = 0 := by
    intro w e; by_contra hne
    have hm1 : P (p.length + 1) := ⟨w, p.cons e, rfl, by
      have hcomp := ConcreteCategory.congr_hom (X.obj.map_comp p e.toPath) x₀
      change ((X.obj.map (p.cons e)).hom x₀) ≠ 0
      have hcomp' : (X.obj.map (p.cons e)).hom x₀ =
          (X.obj.map e.toPath).hom ((X.obj.map p).hom x₀) := hcomp
      rw [hcomp']; exact hne⟩
    have := hm_max (p.length + 1) hm1; omega
  obtain ⟨a, ha⟩ : ∃ a : ℤ, cyclicVertex r a = u := ⟨ZMod.val u.val, by ext; simp⟩
  subst ha
  let pstep : _root_.Quiver.Path (cyclicVertex r a) (cyclicVertex r (a - 1)) :=
    cyclicIntPath r (a := a - 1) (b := a) (by omega)
  have hp_ker : y ∈ LinearMap.ker ((X.obj.map pstep).hom) := by
    change (X.obj.map pstep).hom y = 0
    have hpe : pstep = (cyclicStep r a).toPath := by
      apply cyclicPath_unique_of_length_eq; simp [pstep]
    rw [hpe]; exact hkill _ (cyclicStep r a)
  let f₀ : tubeIndecRep k r a a ⟶ X.obj :=
    (tubeIndecHomLinearEquiv (le_refl a) X.obj).symm ⟨y, hp_ker⟩
  let f : tubeIndec k r a a ⟶ X := ObjectProperty.homMk f₀
  have hf0 : f ≠ 0 := fun h0 ↦ hy (by
    have hval := congrArg (fun g : tubeIndec k r a a ⟶ X ↦
      ((g.hom.app ((Paths.of _).obj (cyclicVertex r a))).hom
        (tubeBasis k r a a ⟨le_refl a, le_refl a⟩))) h0
    change ((f₀.app ((Paths.of _).obj (cyclicVertex r a))).hom
      (tubeBasis k r a a ⟨le_refl a, le_refl a⟩)) = 0 at hval
    rw [← tubeIndecHomLinearEquiv_apply_val (le_refl a) X.obj f₀,
      LinearEquiv.apply_symm_apply] at hval
    exact hval)
  let : Simple (tubeIndec k r a a) := simple_tubeIndec_self a
  have hmono : Mono f := by
    by_contra hnm
    have hk0 : kernel.ι f ≠ 0 := fun hz ↦ hnm (Abelian.mono_of_kernel_ι_eq_zero _ hz)
    let : IsIso (kernel.ι f) := isIso_of_mono_of_ne_zero hk0
    exact hf0 (by rw [← cancel_epi (kernel.ι f), kernel.condition, Limits.comp_zero])
  exact ⟨a, f, hmono⟩

/-- Every simple object in `TubeCat k r` is isomorphic to `tubeIndec k r a a` for some
$a \in \mathbb{Z}$. -/
theorem exists_iso_tubeIndec_self_of_simple {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {S : TubeCat k r} (hS : Simple S) :
    ∃ a : ℤ, Nonempty (S ≅ tubeIndec k r a a) := by
  let : Simple S := hS
  have hSimp := simple_tubeIndec_self (k := k) (r := r)
  obtain ⟨a, ι, _⟩ := exists_simple_mono_of_not_isZero (Simple.not_isZero S)
  let : Simple (tubeIndec k r a a) := hSimp a
  have hne : ι ≠ 0 := fun h0 ↦ Simple.not_isZero (tubeIndec k r a a)
    ((IsZero.iff_id_eq_zero _).mpr ((cancel_mono ι).mp (by simp [h0])))
  let : IsIso ι := isIso_of_mono_of_ne_zero hne
  exact ⟨a, ⟨(asIso ι).symm⟩⟩

/-- **Uniserial structure theorem (classification of indecomposables in `TubeCat k r`)**:
Every indecomposable object of `TubeCat k r` is isomorphic to $M_a^b$ for some integers
$a \le b$. -/
theorem exists_iso_tubeIndec_of_indecomposable {k : Type u} [Field k] {r : ℕ} [NeZero r]
    {X : TubeCat k r} (hX : Indecomposable X) :
    ∃ a b : ℤ, a ≤ b ∧ Nonempty (X ≅ tubeIndec k r a b) := by
  obtain ⟨N₀, hN₀⟩ := X.property.2
  let P : ℕ → Prop := fun m ↦ ∃ (u v : CyclicQuiver r) (p : _root_.Quiver.Path u v),
    p.length = m ∧ X.obj.map p ≠ 0
  have hP0 : P 0 := by
    obtain ⟨v₀, _⟩ := exists_nontrivial_vertex_of_not_isZero hX.1
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X.obj.obj v₀)
    refine ⟨v₀, v₀, _root_.Quiver.Path.nil, rfl, fun h0 ↦ hx₀ ?_⟩
    simpa using ConcreteCategory.congr_hom h0 x₀
  have hP_bound : ∀ m, P m → m ≤ N₀ := by
    rintro m ⟨u, v, p, rfl, hp⟩; by_contra hle; exact hp (hN₀ p (by omega))
  obtain ⟨m, ⟨u, v, p, hpm, hp⟩, hm_max⟩ := exists_nat_max_of_le hP0 hP_bound
  obtain ⟨x, hx⟩ : ∃ x : X.obj.obj u, (X.obj.map p).hom x ≠ 0 := by
    by_contra h; push Not at h; exact hp (ModuleCat.hom_ext (LinearMap.ext h))
  obtain ⟨a, ha⟩ : ∃ a : ℤ, cyclicVertex r a = v := ⟨ZMod.val v.val, by ext; simp⟩
  subst ha
  let b : ℤ := a + m
  have hab : a ≤ b := by omega
  have hu : u = cyclicVertex r b := by
    ext; have hpt := cyclicPath_target_val p
    have hvu : u.val = (cyclicVertex r a).val + (p.length : ZMod r) := by rw [hpt]; ring
    simp [b, hpm, hvu]
  subst hu
  have hp_eq : p = cyclicIntPath r hab := by
    apply cyclicPath_unique_of_length_eq; rw [length_cyclicIntPath, hpm]; omega
  rw [hp_eq] at hx
  have hkill_out : (X.obj.map (cyclicIntPath r (a := a - 1) (b := b) (by omega))).hom x = 0 := by
    by_contra hne0
    have hm1 : P (m + 1) :=
      ⟨cyclicVertex r b, cyclicVertex r (a - 1),
        cyclicIntPath r (a := a - 1) (b := b) (by omega),
        by rw [length_cyclicIntPath]; omega,
        fun h0 ↦ hne0 (ConcreteCategory.congr_hom h0 x)⟩
    have := hm_max (m + 1) hm1; omega
  let ub : Paths (CyclicQuiver r) := (Paths.of _).obj (cyclicVertex r b)
  let ua1 : Paths (CyclicQuiver r) := (Paths.of _).obj (cyclicVertex r (a - 1))
  let pout : ub ⟶ ua1 := cyclicIntPath r (a := a - 1) (b := b) (by omega)
  have hmem_ker : (x : X.obj.obj ub) ∈ LinearMap.ker ((X.obj.map pout).hom) := hkill_out
  let f₀ : tubeIndecRep k r a b ⟶ X.obj := (tubeIndecHomLinearEquiv hab X.obj).symm ⟨x, hmem_ker⟩
  let f : tubeIndec k r a b ⟶ X := ObjectProperty.homMk f₀
  let ua : Paths (CyclicQuiver r) := (Paths.of _).obj (cyclicVertex r a)
  let y_bot : X.obj.obj ua := (X.obj.map (cyclicIntPath r hab : ub ⟶ ua)).hom x
  obtain ⟨φ, hφ⟩ : ∃ φ : (X.obj.obj ua) →ₗ[k] k, φ y_bot = 1 := by
    let e_span := LinearEquiv.toSpanNonzeroSingleton k (X.obj.obj ua) y_bot hx
    let s : Submodule k (X.obj.obj ua) := k ∙ y_bot
    let φ₀ : s →ₗ[k] k := e_span.symm.toLinearMap
    obtain ⟨φ, hφext⟩ := φ₀.exists_extend
    refine ⟨φ, ?_⟩
    have hmem : y_bot ∈ s := Submodule.subset_span rfl
    have h1 := LinearMap.congr_fun hφext ⟨y_bot, hmem⟩
    have h2 : φ₀ ⟨y_bot, hmem⟩ = 1 := by
      dsimp [φ₀]; rw [← show e_span 1 = ⟨y_bot, hmem⟩ from Subtype.ext (one_smul k y_bot),
        LinearEquiv.symm_apply_apply]
    exact h1.trans h2
  let evalLin (u₀ : CyclicQuiver r) {n : ℤ} (hna : a ≤ n) (hnu : cyclicVertex r n = u₀) :
      X.obj.obj ((Paths.of _).obj u₀) →ₗ[k] k :=
    φ.comp (((X.obj.map (cyclicIntPath r hna :
      (Paths.of _).obj (cyclicVertex r n) ⟶ ua)).hom).comp
      (eqToHom (congrArg (fun w ↦ X.obj.obj ((Paths.of _).obj w)) hnu.symm)).hom)
  have evalVertex_map : ∀ {u₀ w₀ : CyclicQuiver r} (q : _root_.Quiver.Path u₀ w₀)
      (z : X.obj.obj ((Paths.of _).obj u₀)) {n : ℤ} (hna : a ≤ n) (hnw : cyclicVertex r n = w₀),
      evalLin w₀ hna hnw ((X.obj.map (q : (Paths.of _).obj u₀ ⟶ (Paths.of _).obj w₀)).hom z) =
        evalLin u₀ (n := n + q.length) (by omega) (by
          have hnw' : (n : ZMod r) = w₀.val := congrArg CyclicQuiver.val hnw
          ext; simp [hnw', cyclicPath_target_val q]) z := by
    intro u₀ w₀ q z n hna hnw
    have hu_eq : cyclicVertex r (n + q.length) = u₀ := by
      have hnw' : (n : ZMod r) = w₀.val := congrArg CyclicQuiver.val hnw
      ext; simp [hnw', cyclicPath_target_val q]
    let p_n : (Paths.of _).obj (cyclicVertex r n) ⟶ ua := cyclicIntPath r hna
    let p_nq : (Paths.of _).obj (cyclicVertex r (n + q.length)) ⟶ ua :=
      cyclicIntPath r (a := a) (b := n + q.length) (by omega)
    have hnat : ∀ (u' w' : CyclicQuiver r) (hu' : cyclicVertex r (n + q.length) = u')
        (hw' : cyclicVertex r n = w') (q' : _root_.Quiver.Path u' w') (_ : q'.length = q.length)
        (z' : X.obj.obj ((Paths.of _).obj u')),
        (X.obj.map p_n).hom
          ((eqToHom (congrArg (fun t ↦ X.obj.obj ((Paths.of _).obj t)) hw'.symm)).hom
            ((X.obj.map (q' : (Paths.of _).obj u' ⟶ (Paths.of _).obj w')).hom z')) =
        (X.obj.map p_nq).hom
          ((eqToHom (congrArg (fun t ↦ X.obj.obj ((Paths.of _).obj t)) hu'.symm)).hom z') := by
      intro u' w' hu' hw' q' hq' z'; subst hu' hw'
      simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
      let qm : (Paths.of _).obj (cyclicVertex r (n + q.length)) ⟶
          (Paths.of _).obj (cyclicVertex r n) := q'
      have hp : qm ≫ p_n = p_nq :=
        cyclicPath_unique_of_length_eq (q'.comp (cyclicIntPath r hna)) _ (by
          rw [_root_.Quiver.Path.length_comp, hq', length_cyclicIntPath, length_cyclicIntPath]
          omega)
      exact (LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (X.obj.map_comp qm p_n)) z').symm.trans
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrArg X.obj.map hp)) z')
    exact congrArg φ (hnat u₀ w₀ hu_eq hnw q rfl z)
  let evalN (w : CyclicQuiver r) (n : ↥(tubeSupport r a b w)) :
      X.obj.obj ((Paths.of _).obj w) →ₗ[k] k :=
    evalLin w (mem_tubeSupport_iff.mp n.2).1.1 (mem_tubeSupport_iff.mp n.2).2
  let g₀ : X.obj ⟶ tubeIndecRep k r a b :=
    { app := fun w ↦ ModuleCat.ofHom
        { toFun := fun z n ↦ evalN w n z
          map_add' := fun z₁ z₂ ↦ funext fun n ↦ (evalN w n).map_add z₁ z₂
          map_smul' := fun c z ↦ funext fun n ↦ (evalN w n).map_smul c z }
      naturality := fun {u₀ w₀} q ↦ by
        apply ModuleCat.hom_ext; ext z; funext n
        let u' : CyclicQuiver r := u₀; let w' : CyclicQuiver r := w₀
        let q' : _root_.Quiver.Path u' w' := q
        have hn := mem_tubeSupport_iff.mp n.2
        have happ := tubeIndecRep_map_apply q'
          (fun n' : ↥(tubeSupport r a b u') ↦
            evalLin u' (mem_tubeSupport_iff.mp n'.2).1.1 (mem_tubeSupport_iff.mp n'.2).2 z) n
          (k := k) (r := r) (a := a) (b := b)
        change evalLin w' hn.1.1 hn.2
            ((X.obj.map (q' : (Paths.of _).obj u' ⟶ (Paths.of _).obj w')).hom z) =
          (((tubeIndecRep k r a b).map q').hom
            (fun n' : ↥(tubeSupport r a b u') ↦
              evalLin u' (mem_tubeSupport_iff.mp n'.2).1.1 (mem_tubeSupport_iff.mp n'.2).2 z)) n
        refine (evalVertex_map q' z hn.1.1 hn.2).trans ((?_ : _ = _).trans happ.symm)
        split_ifs with hqb
        · rfl
        · let p_nq := cyclicIntPath r (a := a) (b := n.1 + q'.length) (by omega)
          have hkill : X.obj.map (p_nq :
              (Paths.of _).obj (cyclicVertex r (n.1 + q'.length)) ⟶ ua) = 0 := by
            by_contra hne0; have hle := hm_max p_nq.length ⟨_, _, p_nq, rfl, hne0⟩
            rw [length_cyclicIntPath] at hle; omega
          dsimp [evalLin]
          exact (congrArg φ ((LinearMap.congr_fun
            ((congrArg ModuleCat.Hom.hom hkill).trans ModuleCat.hom_zero) _).trans
            (LinearMap.zero_apply _))).trans (map_zero φ) }
  let g : X ⟶ tubeIndec k r a b := ObjectProperty.homMk g₀
  have htop : tubeTopEval hab (End.of (f ≫ g)) = 1 := by
    let x' : X.obj.obj ub := x
    have hfx : (f₀.app ub).hom (tubeBasis k r a b ⟨hab, le_refl b⟩) = x' :=
      (tubeIndecHomLinearEquiv_apply_val hab X.obj f₀).symm.trans
        (congrArg Subtype.val (LinearEquiv.apply_symm_apply _ _))
    have heq0 : (eqToHom (rfl : X.obj.obj ub = X.obj.obj ub)).hom x' = x' := by
      rw [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
    exact (tubeTopEval_apply hab _).trans ((congrArg
      (fun t ↦ φ ((X.obj.map (cyclicIntPath r hab : ub ⟶ ua)).hom t))
      ((congrArg _ hfx).trans heq0)).trans hφ)
  let : IsIso (f ≫ g) := isIso_of_tubeTopEval_ne_zero hab (by rw [htop]; exact one_ne_zero)
  let retMap : X ⟶ tubeIndec k r a b := g ≫ inv (f ≫ g)
  have hret : f ≫ retMap = 𝟙 (tubeIndec k r a b) :=
    (Category.assoc f g _).symm.trans (IsIso.hom_inv_id (f ≫ g))
  have hidem : (retMap ≫ f) ≫ (retMap ≫ f) = retMap ≫ f := by
    rw [Category.assoc, ← Category.assoc f retMap f, hret, Category.id_comp]
  have hz_ind : ¬ IsZero (tubeIndec k r a b) := by rw [isZero_tubeIndec_iff]; omega
  rcases TauCeti.idempotent_eq_zero_or_id_of_indecomposable hX hidem with h0 | hid
  · exfalso; apply hz_ind; rw [IsZero.iff_id_eq_zero, ← hret, ← Category.comp_id (f ≫ retMap),
      ← hret]; simp only [Category.assoc]; rw [← Category.assoc retMap f retMap, h0,
      Limits.zero_comp, Limits.comp_zero]
  · exact ⟨a, b, hab, ⟨{ hom := retMap, inv := f, hom_inv_id := hid, inv_hom_id := hret }⟩⟩

end SimplesAndClassification

end RepresentationTheory.Quiver
