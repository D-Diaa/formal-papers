module

public meta import Lean.Elab.Command

/-!
# `PaperLib.Meta.Linter.Common`

Shared `InfoTree` traversal and `MetaM` command-elaboration helpers for
`PaperLib` linters.
-/

public meta section

variable {m : Type → Type} (σ : Type) [Monad m]

open Lean Elab Meta

/-- A copy of `ContextInfo.runMetaM` that preserves messages and current filename. -/
def Lean.Elab.ContextInfo.runMetaMInCommandElabM {α}
    (info : ContextInfo) (lctx : LocalContext) (x : MetaM α) :
    Command.CommandElabM α := do
  let x := (withLocalInstances lctx.decls.toList.reduceOption x).run
    { lctx := lctx } { mctx := info.mctx }
  let initHeartbeats ← IO.getNumHeartbeats
  let ((a, _), st) ←
    x.toIO {
      options := info.options,
      currNamespace := info.currNamespace,
      openDecls := info.openDecls,
      fileName := (← getFileName),
      fileMap := info.fileMap,
      initHeartbeats
    }
    {
      env := info.env,
      ngen := info.ngen,
      infoState := ← getInfoState,
      traceState := ← getTraceState
    }
  modify fun s =>
    { s with
      messages := s.messages ++ st.messages,
      infoState := st.infoState,
      traceState := st.traceState
    }
  return a

/-- Visit nodes in an infotree, scoping `MonadStateOf σ` to each branch. -/
partial def Lean.Elab.InfoTree.visitStateOf [MonadStateOf σ m]
    (visit : ContextInfo → Info → (children : PersistentArray InfoTree) → m Unit) :
    InfoTree → m Unit :=
  go none
where go
  | ctx?, context ctx t => go (ctx.mergeIntoOuter? ctx?) t
  | some ctx, node i cs => do
    let s ← getThe σ
    visit ctx i cs
    discard <| cs.toList.mapM (go <| i.updateContext? ctx)
    set s
  | _, _ => pure ()
