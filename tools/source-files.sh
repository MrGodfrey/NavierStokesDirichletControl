# List the library sources in a checkout or an unpacked release archive.
# Run from the project root, including when another Git repository encloses it.
ns_library_sources() {
  if [ -e .git ]; then
    git ls-files -- NavierStokes.lean 'NavierStokes/*.lean'
  else
    test -f NavierStokes.lean || return 1
    printf '%s\n' NavierStokes.lean
    find NavierStokes -type f -name '*.lean' -print | LC_ALL=C sort
  fi
}
