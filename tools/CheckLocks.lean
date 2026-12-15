import Lean

/-! Compare each downloaded Git dependency with its locked revision. -/

open Lean

def main : IO Unit := do
  let manifest ← IO.ofExcept <| Json.parse (← IO.FS.readFile "lake-manifest.json")
  let packages ← IO.ofExcept <| manifest.getObjValAs? (Array Json) "packages"
  let location ← IO.ofExcept <| manifest.getObjValAs? String "packagesDir"
  let mut mathlib := false
  for p in packages do
    let name ← IO.ofExcept <| p.getObjValAs? String "name"
    let rev ← IO.ofExcept <| p.getObjValAs? String "rev"
    if name == "mathlib" then
      unless rev == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842" do
        throw <| IO.userError "unexpected Mathlib version in manifest"
      mathlib := true
    let dir := (System.FilePath.mk location / name).toString
    let result ← IO.Process.run { cmd := "git", args := #["-C", dir, "rev-parse", "HEAD"] }
    unless result.trimAscii.toString == rev do
      throw <| IO.userError s!"incorrect revision of {name}, expected {rev}, found {result}"
    let diff ← IO.Process.run { cmd := "git", args := #["-C", dir, "diff", "--name-only", "HEAD"] }
    unless diff.isEmpty do
      throw <| IO.userError s!"modified dependency {name}: {diff}"
    IO.println s!"locked {name} {rev}"
  unless mathlib do
    throw <| IO.userError "missing Mathlib dependency"
