-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
import Lean

open Lean

/- Preserve escapes in names introduced by macros, including numeric components. -/
private def exportName (name : Name) : Except String String := do
  let parts ← name.componentsRev.reverse.mapM fun
    | .str _ part => match Name.escapePart part with
      | some escaped => pure escaped
      | none => throw s!"unrepresentable name component in {name}"
    | .num _ index => pure (toString index)
    | .anonymous => throw s!"anonymous name component in {name}"
  return ".".intercalate parts

public def main (files : List String) : IO Unit := do
  for file in files do
    let server : System.FilePath := file ++ ".server"
    let privateFile : System.FilePath := file ++ ".private"
    let paths : Array System.FilePath := #[file, server, privateFile]
    for path in paths do
      unless ← path.pathExists do
        throw (IO.userError s!"missing compiled module part {path}")
    let parts ← readModuleDataParts paths
    let some (data, _) := parts.back?
      | throw (IO.userError s!"empty module data for {file}")
    unless data.isModule do
      throw (IO.userError s!"expected module data for {file}")
    for info in data.constants do
      if info.isUnsafe || info.isPartial then
        IO.eprintln s!"excluded compiler declaration: {info.name}"
      else
        match exportName info.name with
        | .ok literal => IO.println literal
        | .error message => throw (IO.userError message)
